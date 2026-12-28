import PrescribedLp.Residual
import PrescribedLp.EKWeights
import PrescribedLp.IsotropicWeights

/-! # The matrix of the linearization

The normal component is assigned weight one. Its contraction with the
Hessian of a degree-zero extension vanishes.
-/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

variable {a : Pair n α} {b : Input n α} {q : ℝ}
  {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}


theorem hessian_normal_zero (u : C2 n α) (p : RoundSphere n) : hessian u p p p = 0 := by
  have he (x : Ambient n) : fderiv ℝ (lift u) x x = 0 := by
    rw [lift_eq,fderiv_sphereExtend_self]
  have hd := (((lift_reg u (point_ne p)).fderiv_right (m:=1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_id (𝕜:=ℝ) p.val)
  have he' : (fun x => fderiv ℝ (lift u) x (id x)) = (fun _ => (0:ℝ)) := funext he
  rw [he'] at hd
  have hh := DFunLike.congr_fun (hd.unique (hasFDerivAt_const (0:ℝ) p.val)) p.val
  simpa only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.id_apply,id_eq,he,zero_add,second_coe,
    zero_apply] using hh

theorem axis_expansion (y : Ambient n) : ∑ i, y i • axis i = y := by
  ext j
  simp [axis,Pi.single_apply]

theorem hess_expand (Q : Hess n) (y : Ambient n) :
    Q y y = ∑ i, ∑ j, y i * y j * Q (axis i) (axis j) := by
  calc
    _ = Q (∑ i, y i • axis i) y := by rw [axis_expansion]
    _ = ∑ i, y i * Q (axis i) y := by simp only [map_sum,map_smul,Isotropic.clm_sum_apply,smul_apply,smul_eq_mul]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => arg 2; arg 2; rw [← axis_expansion y]
      simp only [map_sum,map_smul,
        smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem contract_coeff (w : Idx n → ℝ) (f : Idx n → Ambient n) (Q : Hess n) :
    contract (EK.coeff w f) Q = ∑ i, w i * Q (f i) (f i) := by
  simp_rw [hess_expand Q (f _)]
  simp only [contract,EK.coeff,Matrix.of_apply,sum_mul,mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def basisPair (i j : Idx n) : Hess n :=
  (innerSL ℝ (axis i)).smulRight (innerSL ℝ (axis j))

theorem basisPair_apply (i j : Idx n) (y : Ambient n) :
    basisPair i j y y = y i * y j := by
  simp [basisPair,axis]

def entry (k : ℕ) (i j : Idx n) (z : Block n) :=
  fderiv ℝ (speedAt k) z (0,basisPair i j,0) + ⟪axis i,z.1⟫ * ⟪axis j,z.1⟫

def coefficients (k : ℕ) (hα : α ≤ 1) (b : Input n α) : Coef n α :=
  fun i j => compose (entry k i j) (blocks hα b)

theorem Admissible.entry_smooth (h : Admissible b) (hk : k ≤ n) (hα : α ≤ 1)
    (i j : Idx n) (p : RoundSphere n) : SmoothNear (entry k i j) (blocks hα b p) := by
  unfold SmoothNear
  filter_upwards [h.speed_smooth hk hα p] with z hz
  exact ((hz.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).add
    ((contDiffAt_const.inner ℝ contDiffAt_fst).mul (contDiffAt_const.inner ℝ contDiffAt_fst))

set_option maxHeartbeats 650000

theorem Admissible.coef_eq (h : Admissible b) (hk : k ≤ n) (hα : α ≤ 1)
    (hp : Principal b.2 p (b.1.1 p) r e) :
    matrix (coefficients k hα b) p = EK.coeff (EK.wt k r) (EK.frame p.val e) := by
  ext i j
  change compose (entry k i j) (blocks hα b) p = _
  rw [(compose_local (h.entry_smooth hk hα i j)).2,blocks_apply,entry,
    hp.differential hk (h.eigen_pos hp)]
  simp only [EK.coeff,Matrix.of_apply,Fin.sum_univ_succ,EK.frame,EK.wt,Fin.cons_zero,
    Fin.cons_succ,one_mul,basisPair_apply,add_zero,block,axis,EuclideanSpace.inner_single_left,
    map_one]
  ring

theorem Admissible.contract_eq (h : Admissible b) (hk : k ≤ n) (hα : α ≤ 1)
    (hp : Principal b.2 p (b.1.1 p) r e) (Q : Hess n) :
    contract (matrix (coefficients k hα b) p) Q =
      Q p p + ∑ i, speedWeight k r i * Q (e i) (e i) := by
  rw [h.coef_eq hk hα hp,contract_coeff,Fin.sum_univ_succ]
  simp only [EK.wt,EK.frame,Fin.cons_zero,Fin.cons_succ,one_mul]


theorem Admissible.uniform (h : Admissible b) (hk0 : 0 < k) (hk : k ≤ n) (hα : α ≤ 1) :
    ∃ l L, PDE.UniformlyEllipticOn univ (matrix (coefficients k hα b)) l L := by
  obtain ⟨M,hM,hm⟩ := h.bounds
  obtain ⟨l,L,hl,hl',hL,hw⟩ := EK.weight_bounds hk0 hk hM
  refine ⟨l,L,hl,hl'.trans hL,?_⟩
  intro p _
  obtain ⟨r,e,hp⟩ := principal_exists b.2 p (b.1.1 p)
  rw [h.coef_eq hk hα hp]
  have hr (i : Fin n) : 1/M ≤ r i ∧ r i ≤ M := by
    rw [← hp.eigen]
    exact hm (p,⟨(e i).val,mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i)⟩)
      (mem_tang.mp (e i).prop)
  have he := EK.frame_orthonormal (norm_sphere_point p) e
  have hw' (i : Idx n) : EK.wt k r i ∈ Icc l L := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [EK.wt,Fin.cons_zero] using (show (1:ℝ) ∈ Icc l L from ⟨hl',hL⟩)
    · simpa only [EK.wt,Fin.cons_succ] using hw r hr j
  exact ⟨EK.coeff_lower he (fun i => (hw' i).1),EK.coeff_upper he fun i => by
    rw [abs_of_pos (hl.trans_le (hw' i).1)]
    exact (hw' i).2⟩

end PrescribedLp.Spherical
