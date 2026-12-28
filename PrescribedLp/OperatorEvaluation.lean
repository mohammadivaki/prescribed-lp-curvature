import PrescribedLp.UniformHolder

/-! # Spatial regularity of evaluation as a bounded linear functional

When the differential is continuous in operator norm, it suffices to
differentiate at every fixed member of the Banach space.
-/
open Filter Topology Metric Set
open scoped ContDiff
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {F : E → Z →L[ℝ] Y} {D : E → Z →L[ℝ] E →L[ℝ] Y} {m : ℕ} {a : ℝ}

theorem op_derivative (hf : ∀ᶠ z in 𝓝 x, ∀ w, HasFDerivAt (fun y => F y w) (D z w) z)
    (hg : ContinuousAt D x) : HasFDerivAt F (D x).flip x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hf.and (hg.eventually (ball_mem_nhds (D x) hc)))
  filter_upwards [ball_mem_nhds x hδ] with y hy
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg _)) fun w => ?_
  have hb (z : E) (hz : z ∈ ball x δ) : ‖D z w - D x w‖ ≤ c * ‖w‖ :=
    ((D z - D x).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (by rw [← dist_eq_norm]; exact (hd hz).2.le) (norm_nonneg w))
  rw [mul_right_comm]
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hd hz).1 w).hasFDerivWithinAt) hb (mem_ball_self hδ) hy

theorem op_succ (ha : 0 < a) (ha' : a ≤ 1)
    (hf : ∀ᶠ z in 𝓝 x, ∀ w, HasFDerivAt (fun y => F y w) (D z w) z)
    (hg : HolderRegularAt m a D x) : HolderRegularAt (m+1) a F x := by
  let L := ContinuousLinearMap.flipₗᵢ ℝ Z E Y
  have hh := HolderRegularAt.smooth_comp ha ha'
    (L.contDiff.contDiffAt (n:=(m:WithTop ℕ∞)+1)) hg
  have hd : ∀ᶠ y in 𝓝 x, HasFDerivAt F (L (D y)) y := by
    filter_upwards [hf.eventually_nhds,hg.cont.eventually (by simp)] with y hy hcy
    exact op_derivative hy hcy.continuousAt
  apply HolderRegularAt.of_deriv
  · exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hd,fun _ hz => hz⟩,hh.cont⟩
  exact hh.congr (hd.mono fun _ hy => hy.fderiv)

theorem op_lipschitz {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᶠ z in 𝓝 x, ∀ w, DifferentiableAt ℝ (fun y => F y w) z ∧
      ‖fderiv ℝ (fun y => F y w) z‖ ≤ M*‖w‖) : HolderRegularAt 0 1 F x := by
  obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp hf
  have he : LipschitzOnWith ⟨M,hM⟩ F (ball x d) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [dist_eq_norm,dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) fun w => ?_
    rw [mul_right_comm]
    exact (convex_ball x d).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (hB ha w).1) (fun a ha => (hB ha w).2) hz hy
  have hu := ball_mem_nhds x hd
  refine ⟨contDiffAt_zero.mpr ⟨_,hu,he.continuousOn⟩,M,hM,_,hu,fun y hy z hz => ?_⟩
  rw [dist_zero_jet,Real.rpow_one]
  exact he.dist_le_mul y hy z hz

end PrescribedLp.Spherical
