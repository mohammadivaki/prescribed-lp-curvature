import PrescribedLp.LinearPath
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian

/-! # The shifted Laplacian as an operator on the Hölder spaces -/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace Laplacian
open scoped NNReal ContDiff RealInnerProductSpace Manifold
noncomputable section

namespace PrescribedLp.Spherical

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {α : ℝ≥0} {n : ℕ}

def traceL (n : ℕ) : Hess n →L[ℝ] ℝ :=
  ∑ i : Idx n, (ContinuousLinearMap.apply ℝ ℝ (axis i)).comp
    (ContinuousLinearMap.apply ℝ _ (axis i))

theorem traceL_eq (Q : Hess n) : traceL n Q = ∑ i, Q (axis i) (axis i) := by
  simp [traceL]

def shifted (n : ℕ) (α : ℝ≥0) : Lin n α :=
  value - HolderSpace.compLeftL (traceL n) ∘L hessian

theorem shifted_at (u : C2 n α) (p : RoundSphere n) :
    shifted n α u p = value u p - ∑ i, hessian u p (axis i) (axis i) := by
  simp [shifted,traceL_eq]

theorem contract_one (Q : Hess n) : contract 1 Q = ∑ i, Q (axis i) (axis i) := by
  simp [contract,Matrix.one_apply]

def identityCoef (n : ℕ) (α : ℝ≥0) : Coef n α :=
  fun i j => HolderSpace.const ((1:EK.Mat n) i j)

theorem identityCoef_eq (p : RoundSphere n) : matrix (identityCoef n α) p = 1 := rfl

theorem shifted_elliptic (n : ℕ) (α : ℝ≥0) : Elliptic (shifted n α) := by
  refine ⟨identityCoef n α,HolderSpace.const 1,?_,fun _ => one_pos,?_,1,1,one_pos,le_rfl,?_⟩
  · intro u p
    rw [identityCoef_eq,contract_one,HolderSpace.const_apply,one_mul,shifted_at]
  · intro p Q h
    rw [identityCoef_eq,contract_one]
    exact sum_nonpos fun _ _ => h _
  · intro p _
    rw [identityCoef_eq]
    constructor
    · intro w
      rw [Matrix.toQuadraticForm'_apply,Matrix.one_mulVec,one_mul]
      exact le_of_eq (by rw [← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct,star_trivial])
    · intro v w
      rw [Matrix.one_mulVec,one_mul]
      have h := abs_real_inner_le_norm w v
      rwa [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,mul_comm] at h

theorem shifted_laplacian (u : C2 n α) (p : RoundSphere n) :
    shifted n α u p = value u p -
      Manifold.laplaceBeltrami (𝓡 n) (value u : RoundSphere n → ℝ) p := by
  have he : (value u : RoundSphere n → ℝ) = lift u ∘ Subtype.val :=
    funext fun _ => (lift_coe _ _).symm
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (value u : RoundSphere n → ℝ) := by
    rw [he]
    exact sphere_smooth_of_contDiffAt fun x hx => lift_reg u (by intro h; simp [h] at hx)
  have hh := laplacian_sphereExtend (point_ne p) (hc _)
  have hp := point_coe p (point_ne p)
  unfold point at hp
  rw [hp,norm_sphere_point,one_pow,div_one,← lift_eq,
    laplacian_eq_sum_fderiv_fderiv_orthonormalBasis (EuclideanSpace.basisFun (Idx n) ℝ),
    second_coe] at hh
  rw [shifted_at,← hh]
  simp [axis]

end PrescribedLp.Spherical
