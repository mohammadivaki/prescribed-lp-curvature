import PrescribedLp.UniformSequence
import PrescribedLp.UniformHolder

/-! # Uniform C^r bounds and the Hölder class of the associated function -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000

def NearBounds (r : ℕ) (F : ℕ → E → Y) (x : E) (M : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ j, ContDiffAt ℝ r (F j) y ∧
    ∀ i ≤ r, ‖iteratedFDeriv ℝ i (F j) y‖ ≤ M

variable {F : ℕ → E → Y} {r : ℕ}

theorem NearBounds.deriv (h : NearBounds (r+1) F x M) :
    NearBounds r (fun j => fderiv ℝ (F j)) x M := by
  filter_upwards [h] with y hy j
  refine ⟨(hy j).1.fderiv_right (by simp),fun i hi => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact (hy j).2 _ (Nat.succ_le_succ hi)

theorem NearBounds.values [FiniteDimensional ℝ Y] (h : NearBounds r F x M) :
    ∀ᶠ y in 𝓝 x, ∀ j, bundle F y (idx j) = F j y := by
  filter_upwards [h] with y hy j
  exact pack_apply (u:=fun i => F i y)
    (fun i => by simpa only [norm_iteratedFDeriv_zero] using (hy i).2 0 (Nat.zero_le _)) j

theorem NearBounds.lip [FiniteDimensional ℝ Y] (h : NearBounds (r+1) F x M) :
    HolderRegularAt 0 1 (bundle F) x := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ((h.self_of_nhds 0).2 0 (Nat.zero_le _))
  obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp (h.and h.values)
  have he : LipschitzOnWith ⟨M,hM⟩ (bundle F) (ball x d) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => dist_le
      (mul_nonneg hM dist_nonneg) fun j => ?_
    rw [(hB hy).2 j,(hB hz).2 j,dist_eq_norm,dist_eq_norm]
    exact (convex_ball x d).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => ((hB ha).1 j).1.differentiableAt (by simp))
      (fun a ha => by change ‖fderiv ℝ (F j) a‖ ≤ M; simpa only [norm_iteratedFDeriv_one] using ((hB ha).1 j).2 1 (by omega))
      hz hy
  have hu := ball_mem_nhds x hd
  refine ⟨contDiffAt_zero.mpr ⟨_,hu,he.continuousOn⟩,M,hM,_,hu,fun y hy z hz => ?_⟩
  rw [dist_zero_jet,Real.rpow_one]
  exact he.dist_le_mul y hy z hz

theorem NearBounds.derivative [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (h : NearBounds (r+2) F x M) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt (bundle F)
      (gather E Y (bundle (fun j => fderiv ℝ (F j)) y)) y := by
  have hd := h.deriv.lip.cont
  have he : ∀ᶠ y in 𝓝 x, ∀ j, HasFDerivAt (fun z => bundle F z (idx j))
      (bundle (fun i => fderiv ℝ (F i)) y (idx j)) y := by
    filter_upwards [h,h.values.eventually_nhds,h.deriv.values] with y hy hv hv' j
    rw [hv' j]
    exact ((hy j).1.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
      (hv.mono fun z hz => hz j)
  filter_upwards [he.eventually_nhds,hd.eventually (by simp)] with y hy he'
  exact has_derivative hy he'.continuousAt

theorem NearBounds.regular [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (h : NearBounds (r+1) F x M) : HolderRegularAt r 1 (bundle F) x := by
  induction r generalizing Y with
  | zero => exact h.lip
  | succ r ih =>
    have hd := h.derivative
    have hh := ih h.deriv
    have hc := HolderRegularAt.smooth_comp (m:=r) (by norm_num : (0:ℝ) < 1) le_rfl
      ((gather E Y).contDiff.contDiffAt (n:=(r:WithTop ℕ∞)+1)) hh
    apply HolderRegularAt.of_deriv
    · exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hd,fun _ hz => hz⟩,hc.cont⟩
    exact hc.congr (hd.mono fun _ hy => hy.fderiv)

end PrescribedLp.Uniform
