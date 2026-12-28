import PrescribedLp.Projected
import PrescribedLp.SpectrumTrace

/-! # Evaluation in principal directions -/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

theorem radii_lift (u : C2 n α) (v : Ambient n → ℝ) (p : RoundSphere n) (y : Ambient n) :
    radiiForm (lift u) v p y = hessian u p y y + v p := by
  have he := radiiForm_hessian (lift_reg u (point_ne p)) y
  rw [second_coe,lift_eq,fderiv_sphereExtend_self,sub_zero] at he
  simpa [radiiForm,lift_eq] using congrArg (· + v p) he

def block (u : C2 n α) (p : RoundSphere n) (d : ℝ) : Block n := (p,hessian u p,d)

set_option maxHeartbeats 850000

structure Principal (u : C2 n α) (p : RoundSphere n) (d : ℝ) (r : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (tang p.val)) : Prop where
  has : HasRadii p (fun y => hessian u p y y + d) r
  diag : coords (EK.frame p.val e) (block u p d) =
    Matrix.diagonal (Fin.cons (α:=fun _ => ℝ) 0 r)
  eigen : ∀ i, hessian u p (e i) (e i) + d = r i

theorem principal_exists (u : C2 n α) (p : RoundSphere n) (d : ℝ) :
    ∃ r e, Principal u p d r e := by
  have hp := norm_sphere_point p
  let L : tang p.val →ₗ[ℝ] (tang p.val →L[ℝ] ℝ) :=
    { toFun := fun v ↦ (hessian u p v).comp (tang p.val).subtypeL
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro a v; ext z; simp }
  let T : tang p.val →ₗ[ℝ] tang p.val :=
    (InnerProductSpace.toDual ℝ (tang p.val)).symm.toLinearEquiv.toLinearMap.comp L +
      d • LinearMap.id
  have heq (v w : tang p.val) : ⟪T v,w⟫ = hessian u p v w + d * ⟪v,w⟫ := by
    change ⟪(InnerProductSpace.toDual ℝ (tang p.val)).symm (L v) + d • v,w⟫ = _
    rw [inner_add_left,real_inner_smul_left,InnerProductSpace.toDual_symm_apply]
    rfl
  have hsym : T.IsSymmetric := by
    intro v w
    rw [real_inner_comm (T w) v,heq,heq,real_inner_comm v w,← second_coe,
      (lift_reg u (point_ne p)).isSymmSndFDerivAt (by simp) v.val w.val]
  obtain ⟨r,e,hmono,he,hrep⟩ := spectral_resolution (tang_dim hp) T hsym
  have ht (v : tang p.val) (hv : ‖v‖ = 1) : hessian u p v v + d = ⟪T v,v⟫ := by
    rw [heq,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  refine ⟨r,e,rayleigh hp e hmono (fun v hv ↦ (ht v hv).trans (hrep v)),?_,fun a ↦ ?_⟩
  · ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [coords,EK.frame,projected_pair,block,proj_self hp]
    · simp [coords,EK.frame,projected_pair,block,proj_self hp,Matrix.diagonal_apply]
    · simp [coords,EK.frame,projected_pair,block,proj_self hp]
    · simp only [coords,Matrix.of_apply,EK.frame,Fin.cons_succ,projected_pair,block,proj_tan]
      change hessian u p (e b) (e a) + d * ⟪e b,e a⟫ = _
      rw [← heq,he,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal,Matrix.diagonal_apply]
      by_cases h : a = b <;> simp [h, Ne.symm]
  · rw [ht (e a) (e.orthonormal.norm_eq_one a),he,real_inner_smul_left,
      real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,one_pow,mul_one]

variable {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}

theorem Principal.sigma (h : Principal u p d r e) (j : ℕ) (hj : j ≤ n) :
    Spherical.sigma j (block u p d) = elem j r := by
  rw [sigma_coords (EK.frame_orthonormal (norm_sphere_point p) e) j hj,h.diag,
    minorSum_diag,elem_cons_zero]

def speedAt (k : ℕ) (z : Block n) :=
  ((n.choose k : ℝ) / (sigma (n-k) z / sigma n z)) ^ (k : ℝ)⁻¹

theorem Principal.speed_eq (h : Principal u p d r e) (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    speedAt k (block u p d) = speed k r := by
  rw [speedAt,h.sigma _ (Nat.sub_le n k),h.sigma _ le_rfl,speed,curvature_quotient hk hr]

theorem speedAt_smooth (hk : k ≤ n) {z : Block n} (ha : 0 < sigma (n-k) z)
    (hb : 0 < sigma n z) : ContDiffAt ℝ ∞ (speedAt k) z := by
  unfold speedAt
  apply ContDiffAt.rpow_const_of_ne
  · exact contDiffAt_const.div ((sigma_smooth n _).contDiffAt.div
      (sigma_smooth n _).contDiffAt hb.ne') (div_pos ha hb).ne'
  · exact (div_pos (choose_pos hk) (div_pos ha hb)).ne'

end PrescribedLp.Spherical
