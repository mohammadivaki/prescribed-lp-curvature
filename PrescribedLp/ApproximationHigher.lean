import PrescribedLp.Approximation

/-! # Smooth approximation to arbitrary finite order

The same even mollifiers approximate the compactly supported radial
extension with all derivatives through order ℓ. In particular the higher
norms of the data occurring in Theorem 2.5 remain uniformly bounded.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace PrescribedLp.Approximation

variable {n ℓ m : ℕ} {f : Ambient n → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Ambient n → E}

theorem small_error_all (hg : ContDiff ℝ ℓ g) (hc : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ φ : ContDiffBump (0 : Ambient n),
      φ.rOut ≤ δ → ∀ i ≤ ℓ, ∀ x,
        dist (iteratedFDeriv ℝ i (mollify φ g) x) (iteratedFDeriv ℝ i g x) ≤ ε := by
  induction ℓ generalizing E with
  | zero =>
    obtain ⟨d,hd,hh⟩ := small_error hg.continuous hc hε
    refine ⟨d,hd,fun φ hφ i hi x => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ (Ambient n) E).symm.isometry.dist_eq _ _).le.trans
      (hh φ hφ x)
  | succ ℓ ih =>
    obtain ⟨a,ha,ha'⟩ := small_error hg.continuous hc hε
    have hg' : ContDiff ℝ ℓ (fderiv ℝ g) := hg.fderiv_right (by simp)
    obtain ⟨b,hb,hb'⟩ := ih hg' (hc.fderiv ℝ)
    refine ⟨min a b,lt_min ha hb,fun φ hφ i hi x => ?_⟩
    cases i with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ (Ambient n) E).symm.isometry.dist_eq _ _).le.trans
        (ha' φ (le_min_iff.mp hφ).1 x)
    | succ i =>
      have hh := hb' φ (le_min_iff.mp hφ).2 i (Nat.le_of_succ_le_succ hi) x
      rw [← mollify_deriv φ (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ℓ.succ)) hc] at hh
      simpa [iteratedFDeriv_succ_eq_comp_right] using hh

theorem approximate_all (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ℓ f x) (he : SymmetricData f)
    {ε : ℝ} (hε : 0 < ε) : ∃ u : Ambient n → ℝ, SymmetricData u ∧ ContDiff ℝ ∞ u ∧
      ∀ i ≤ ℓ, ∀ x, dist (iteratedFDeriv ℝ i u x) (iteratedFDeriv ℝ i (annulus f) x) ≤ ε := by
  have hh := annulus_regular hd
  obtain ⟨d,hd',h⟩ := small_error_all hh (annulus_compact f) hε
  let φ : ContDiffBump (0 : Ambient n) := ⟨d/2,d,half_pos hd',half_lt_self hd'⟩
  exact ⟨mollify φ (annulus f),mollify_even φ (annulus_even he),
    mollify_smooth φ hh.continuous,h φ le_rfl⟩


end PrescribedLp.Approximation

