import PrescribedLp.Isometric

/-! # Smoothness of maps with values in closed subspaces -/
open Filter Topology Set
open scoped ContDiff
noncomputable section

namespace PrescribedLp.Spherical

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace F] {f : E → F} {x : E}

theorem finite_into_isometry (i : F →ₗᵢ[ℝ] G) {m : ℕ}
    (h : ContDiffAt ℝ m (i ∘ f) x) : ContDiffAt ℝ m f x := by
  induction m generalizing F G with
  | zero =>
    simp only [Nat.cast_zero,contDiffAt_zero] at h ⊢
    obtain ⟨U,hU,hc⟩ := h
    exact ⟨U,hU,i.isometry.isEmbedding.isInducing.continuousOn_iff.mpr hc⟩
  | succ m ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt] at h ⊢
    obtain ⟨d,⟨U,hU,hd⟩,hc⟩ := h
    have hh (y) (hy : y ∈ U) :=
      (differentiable_into_isometry i (hd y hy).differentiableAt).hasFDerivAt
    refine ⟨fderiv ℝ f,⟨U,hU,hh⟩,?_⟩
    let j : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) := i.postcomp
    apply ih j
    apply hc.congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    exact (i.toContinuousLinearMap.hasFDerivAt.comp y (hh _ hy)).unique (hd y hy)

theorem smooth_into_isometry (i : F →ₗᵢ[ℝ] G)
    (h : ContDiffAt ℝ ∞ (i ∘ f) x) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun m => finite_into_isometry i (contDiffAt_infty.mp h m)

end PrescribedLp.Spherical
