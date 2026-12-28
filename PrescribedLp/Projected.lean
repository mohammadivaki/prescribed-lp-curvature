import PrescribedLp.LinearOperator
import PrescribedLp.GradientMatrix

/-! # The matrix of radii in fixed coordinates

Projection onto the tangent plane leaves one zero eigenvalue. The sums of
principal minors through order n are unchanged by this extra zero.
-/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {x : Ambient n}

theorem elem_cons_zero (k : ℕ) (r : Fin n → ℝ) :
    elem k (Fin.cons (α:=fun _ => ℝ) 0 r) = elem k r := by
  let f := Fin.succEmb n
  have he : (univ : Finset (Fin n)).map f = univ.erase 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [f]
    · simp [f]
  have hsub : ((univ : Finset (Fin (n+1))).erase 0).powersetCard k ⊆ univ.powersetCard k :=
    fun I hI => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hI).2⟩
  unfold elem
  rw [← sum_subset hsub (by
    intro I hI hI'
    have h0 : 0 ∈ I := by
      by_contra hn
      exact hI' (mem_powersetCard.mpr
        ⟨fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hn hi,mem_univ _⟩,
          (mem_powersetCard.mp hI).2⟩)
    exact prod_eq_zero h0 (by simp)),← he,powersetCard_map,sum_map]
  apply sum_congr rfl
  intro I _
  change (∏ i ∈ I.map f, Fin.cons (α:=fun _ => ℝ) 0 r i) = _
  rw [prod_map]
  simp [f]

abbrev Block (n : ℕ) := Ambient n × Hess n × ℝ

def proj (x : Ambient n) : Ambient n →L[ℝ] Ambient n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ x).smulRight x

theorem proj_apply (x v : Ambient n) : proj x v = v - ⟪x,v⟫ • x := rfl
theorem proj_self (hx : ‖x‖ = 1) : proj x x = 0 := by
  simp [proj_apply,hx]

theorem proj_tan (v : tang x) : proj x v = v := by
  rw [proj_apply,mem_tang.mp v.prop,zero_smul,sub_zero]

theorem proj_symm (x v w : Ambient n) : ⟪proj x v,w⟫ = ⟪v,proj x w⟫ := by
  rw [proj_apply,proj_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v x,mul_comm]

def projected (z : Block n) : Ambient n →ₗ[ℝ] Ambient n :=
  let P := (proj z.1).toLinearMap
  let U := (InnerProductSpace.toDual ℝ (Ambient n)).symm.toLinearEquiv.toLinearMap
  P.comp ((U.comp z.2.1.toLinearMap + z.2.2 • LinearMap.id).comp P)

theorem projected_pair (z : Block n) (v w : Ambient n) :
    ⟪projected z v,w⟫ = z.2.1 (proj z.1 v) (proj z.1 w) +
      z.2.2 * ⟪proj z.1 v,proj z.1 w⟫ := by
  change ⟪proj z.1 ((InnerProductSpace.toDual ℝ (Ambient n)).symm (z.2.1 (proj z.1 v)) +
    z.2.2 • proj z.1 v),w⟫ = _
  rw [proj_symm,inner_add_left,real_inner_smul_left,InnerProductSpace.toDual_symm_apply]

def coords (e : Idx n → Ambient n) (z : Block n) : EK.Mat n :=
  Matrix.of (fun i j => ⟪projected z (e j),e i⟫)

theorem coords_eq (e : OrthonormalBasis (Idx n) ℝ (Ambient n)) (z : Block n) :
    coords e z = LinearMap.toMatrix e.toBasis e.toBasis (projected z) := by
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,real_inner_comm]
  rfl

theorem coords_invariant {e : Idx n → Ambient n} (he : Orthonormal ℝ e) (z : Block n) :
    (coords axis z).charpoly = (coords e z).charpoly := by
  let E := EuclideanSpace.basisFun (Idx n) ℝ
  let F := OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Ambient,Idx])).ge
  have he' : (E : Idx n → Ambient n) = axis := by funext i; simp [E,axis]
  have hf' : (F : Idx n → Ambient n) = e := by unfold F; rw [OrthonormalBasis.coe_mk]
  rw [← he',← hf',coords_eq,coords_eq,LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

def sigma (j : ℕ) (z : Block n) := minorSum j (coords axis z)

theorem sigma_coords {e : Idx n → Ambient n} (he : Orthonormal ℝ e) (j : ℕ) (hj : j ≤ n)
    (z : Block n) : sigma j z = minorSum j (coords e z) :=
  minorSum_invariant (hj.trans (Nat.le_succ n)) (coords_invariant he z)

theorem coords_smooth (e : Idx n → Ambient n) (i j : Idx n) :
    ContDiff ℝ ∞ (fun z : Block n => coords e z i j) := by
  simp only [coords,Matrix.of_apply,projected_pair,proj_apply]
  have hp (v : Ambient n) : ContDiff ℝ ∞ (fun z : Block n => v - ⟪z.1,v⟫ • z.1) :=
    contDiff_const.sub ((contDiff_fst.inner ℝ contDiff_const).smul contDiff_fst)
  exact ((((contDiff_fst.comp contDiff_snd).clm_apply (hp (e j))).clm_apply (hp (e i))).add
    ((contDiff_snd.comp contDiff_snd).mul ((hp (e j)).inner ℝ (hp (e i)))))

theorem sigma_smooth (n j : ℕ) : ContDiff ℝ ∞ (sigma (n:=n) j) := by
  classical
  unfold sigma minorSum
  apply ContDiff.sum
  intro I _
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro τ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  exact fun i _ => coords_smooth axis (τ i).val i.val

end PrescribedLp.Spherical
