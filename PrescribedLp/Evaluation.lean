import TauCeti.Analysis.Holder.Postcomposition

/-! # Differentiation of a family of Hölder functions

We apply the mean value inequality to point evaluations and to their
differences. Continuity of the candidate differential in the Hölder norm
then suffices for Fréchet differentiability.
-/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Spherical

variable {α : ℝ≥0} {X E Y : Type} [MetricSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : E}

theorem derivative_of_evaluations {f : E → HolderSpace α X Y}
    {L : E → E →L[ℝ] HolderSpace α X Y} (hc : ContinuousAt L x)
    (hf : ∀ᶠ z in 𝓝 x, ∀ p : X, HasFDerivAt (fun y => f y p) (HolderSpace.evalCLM p ∘L L z) z) :
    HasFDerivAt f (L x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp
    (hf.and (hc.eventually (ball_mem_nhds (L x) (half_pos hε))))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let R := f y - f x - L x (y-x)
  let M := (ε / 2) * ‖y-x‖
  have hm : 0 ≤ M := mul_nonneg (half_pos hε).le (norm_nonneg _)
  have he (T : HolderSpace α X Y →L[ℝ] Y)
      (hd : ∀ z ∈ ball x r, HasFDerivAt (T ∘ f) (T ∘L L z) z) :
      ‖T R‖ ≤ M * ‖T‖ := by
    let g (z : E) := T (f z) - (T ∘L L x) z
    have hg (z) (hz : z ∈ ball x r) :
        HasFDerivWithinAt g (T ∘L L z - T ∘L L x) (ball x r) z :=
      ((hd z hz).sub (T ∘L L x).hasFDerivAt).hasFDerivWithinAt
    have hb (z) (hz : z ∈ ball x r) : ‖T ∘L L z - T ∘L L x‖ ≤ ‖T‖ * (ε/2) := by
      rw [← ContinuousLinearMap.comp_sub]
      refine (T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp (hB hz).2).le
    have hall := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hb
      (mem_ball_self hr) hy
    have hR : T R = g y - g x := by simp [R,g]; abel
    rw [hR]
    exact hall.trans_eq (by unfold M; ring)
  have h₁ (p : X) : ‖R p‖ ≤ M := by
    rw [← HolderSpace.evalCLM_apply]
    refine (he (HolderSpace.evalCLM p) ?_).trans ?_
    · intro z hz
      simpa only [Function.comp_def,HolderSpace.evalCLM_apply] using (hB hz).1 p
    exact mul_le_of_le_one_right hm (HolderSpace.norm_evalCLM_le_one _)
  have h₂ (p q : X) : ‖R p - R q‖ ≤ M * dist p q ^ (α:ℝ) := by
    let T : HolderSpace α X Y →L[ℝ] Y := HolderSpace.evalCLM p - HolderSpace.evalCLM q
    have hd (z) (hz : z ∈ ball x r) : HasFDerivAt (T ∘ f) (T ∘L L z) z := by
      unfold T
      rw [ContinuousLinearMap.sub_comp]
      simpa only [Function.comp_def,sub_apply,HolderSpace.evalCLM_apply] using
        (((hB hz).1 p).fun_sub ((hB hz).1 q))
    have ht : ‖T‖ ≤ dist p q ^ (α:ℝ) := by
      unfold T
      rw [← dist_eq_norm]
      simpa using (HolderSpace.holderWith_evalCLM (α:=α) (Y:=Y)).dist_le p q
    simpa [T] using (he T hd).trans (mul_le_mul_of_nonneg_left ht hm)
  exact (HolderSpace.norm_le_of_norm_le_of_norm_sub_le (f:=R) hm hm h₁ h₂).trans_eq
    (by unfold M; ring)

end PrescribedLp.Spherical
