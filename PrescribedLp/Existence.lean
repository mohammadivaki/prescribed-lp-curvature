import PrescribedLp.IndexFour
import PrescribedLp.SupportSolution

/-! # The prescribed Lp curvature problem, Theorem 1.1 -/

open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Spherical

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {n k ℓ : ℕ} {p : ℝ} {f : Ambient n → ℝ}

set_option maxHeartbeats 850000

/-- The degree argument for C⁴ data, with q = 1 + (p−1)/k. -/
theorem existence_C4 (hk0 : 0 < k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hf : Positive f) (he : SymmetricData f) (hd : EK.Smooth 4 f) :
    ∃ s, Prescribed k p f s ∧ EK.Smooth 4 s := by
  let g := rootDatum k f
  have hg := rootDatum_positive hk.le hf
  have hg' : EK.Smooth 4 g := rootDatum_smooth hk.le hf hd
  have hge : SymmetricData g := fun x hx => by simp only [g,rootDatum,he x hx]
  obtain ⟨hq,hq'⟩ := exponent_bounds hk0 hp hpk
  obtain ⟨α,hα,hα'⟩ := exists_between (zero_lt_one : (0:ℝ≥0) < 1)
  obtain ⟨d,hrep⟩ := scalar_lift (u:=g) hα'.le (hg'.lower (by norm_num))
  have h : Problem k (exponent k p) g d := ⟨hk0,hk.le,hq,hq',hg,hge,hg',hrep,hα,hα'⟩
  obtain ⟨w,hw⟩ := h.even_fixed hk hp hpk hf hd
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have heq := h.fixed ht hw
  rw [blend_one] at heq
  exact ⟨_,(prescribed_iff_auxiliary hk0.ne' hk.le hf (h.even_solution ht w)).mpr heq,
    (h.solution_aux ht w).2⟩

theorem smooth_solvability (hk0 : 0 < k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1) :
    SmoothSolvability n k p :=
  fun _ hf he hd => existence_C4 hk0 hk hp hpk hf he
    (fun _ _ => hd.contDiffAt.of_le (by simp))

/-- Theorem 1.1 for data represented by any C^ℓ extension near the sphere. -/
theorem theorem_1_1_extension (hk0 : 0 < k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hℓ : 2 ≤ ℓ) (hf : Positive f) (he : SymmetricData f)
    (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ℓ f x) :
    ∃ s, Prescribed k p f s ∧ HypersurfaceSolution k p f s ℓ ∧
      Ray s ∧ ∀ α : ℝ, 0 < α → α < 1 → ClassOn (ℓ+1) α s :=
  finite_data hk0 hk hp hpk hℓ hf he hd (smooth_solvability hk0 hk hp hpk)

/-- Theorem 1.1. The same origin-symmetric strictly convex hypersurface
is of class C^{ℓ+1,α} for every 0 < α < 1 and satisfies (1.1). -/
theorem theorem_1_1 (hk0 : 1 ≤ k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hℓ : 2 ≤ ℓ) (f : RoundSphere n → ℝ)
    (hf : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) (hd : ContMDiff (𝓡 n) 𝓘(ℝ) ℓ f) :
    ∃ s, Prescribed k p (sphereExtend f) s ∧ HypersurfaceSolution k p (sphereExtend f) s ℓ ∧
      Ray s ∧ ∀ α : ℝ, 0 < α → α < 1 → ClassOn (ℓ+1) α s := by
  apply theorem_1_1_extension hk0 hk hp hpk hℓ
  · intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change 0 < sphereExtend f a
    rw [sphereExtend_coe]
    exact hf a
  · intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change sphereExtend f (-a : RoundSphere n) = sphereExtend f a
    rw [sphereExtend_coe,sphereExtend_coe,he]
  · exact fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hd _)

/-- For smooth data, one support function and its hypersurface are smooth. -/
theorem theorem_1_1_smooth (hk0 : 1 ≤ k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (f : RoundSphere n → ℝ)
    (hf : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) (hd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    ∃ s, Prescribed k p (sphereExtend f) s ∧ GeometricSolution k p (sphereExtend f) s ∞ ∧
      Ray s ∧ EK.Smooth ∞ s ∧ BoundaryRegular (body s) ∞ := by
  refine smooth_data hk0 hk hp hpk ?_ ?_ ?_ (smooth_solvability hk0 hk hp hpk)
  · intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change 0 < sphereExtend f a
    rw [sphereExtend_coe]
    exact hf a
  · intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change sphereExtend f (-a : RoundSphere n) = sphereExtend f a
    rw [sphereExtend_coe,sphereExtend_coe,he]
  · exact fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hd _)

end PrescribedLp
