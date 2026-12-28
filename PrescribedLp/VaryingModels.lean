import PrescribedLp.VaryingJets

/-! # Smoothness in the norm of the higher Hölder spaces -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform
variable {j : ℕ} {x : Ambient n}
  {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {z : Z}
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 12
variable [CompleteSpace Y]

theorem HolderModel.varies (M : HolderModel n m j α Y)
    (hα : 0 < α) (hα' : α ≤ 1) {u : Z → M.E} (h : ContDiffAt ℝ ∞ u z) :
    Varies α z m (fun t => radial j (M.inc (u t))) := by
  induction m generalizing j Y with
  | zero =>
    exact ⟨⟨M.inc ∘ u,M.inc.contDiff.contDiffAt.comp z h,
      Eventually.of_forall fun _ _ => (radial_coe _ _ _).symm⟩,
      Eventually.of_forall fun t => (M.range_iff _).mp ⟨u t,rfl⟩⟩
  | succ m ih =>
    refine ⟨⟨M.inc ∘ u,M.inc.contDiff.contDiffAt.comp z h,
      Eventually.of_forall fun _ _ => (radial_coe _ _ _).symm⟩,
      Eventually.of_forall fun t => (M.range_iff _).mp ⟨u t,rfl⟩,?_⟩
    let N := HolderModel.ofOrder n hα hα' m (j+1) (Ambient n →L[ℝ] Y)
    obtain ⟨e,he⟩ := M.decompose N hα hα'
    have hc : ContDiffAt ℝ ∞ (fun t => (e (u t)).val.2) z :=
      (N.compatible.subtypeL.contDiff.contDiffAt.comp z (e.contDiff.contDiffAt.comp z h)).snd
    apply (ih N hc).congr
    refine Eventually.of_forall fun t x hx => ?_
    exact (eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).mono (he (u t)).2

theorem Varies.model (M : HolderModel n m j α Y)
    (hα : 0 < α) (hα' : α ≤ 1) {u : Z → M.E}
    (h : Varies α z m (fun t => radial j (M.inc (u t)))) :
    ContDiffAt ℝ ∞ u z := by
  have hc : ContDiffAt ℝ ∞ (M.inc ∘ u) z := by
    obtain ⟨v,hv,he⟩ := h.value
    apply hv.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    exact HolderSpace.ext fun p => ((ht p).trans (radial_coe _ _ _)).symm
  induction m generalizing j Y with
  | zero =>
    have hs : Function.Surjective M.inc := fun g =>
      (M.range_iff g).mpr (class_zero_radial hα hα' _ _)
    let e := ContinuousLinearEquiv.ofBijective M.inc (LinearMap.ker_eq_bot.mpr M.injective)
      (LinearMap.range_eq_top.mpr hs)
    exact e.symm.contDiff.contDiffAt.comp z hc |>.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (e.symm_apply_apply (u t)).symm)
  | succ m ih =>
    let N := HolderModel.ofOrder n hα hα' m (j+1) (Ambient n →L[ℝ] Y)
    obtain ⟨e,he⟩ := M.decompose N hα hα'
    let v := fun t => (e (u t)).val.2
    have hv : Varies α z m (fun t => radial (j+1) (N.inc (v t))) := by
      apply h.deriv.congr
      refine Eventually.of_forall fun t x hx => ?_
      exact (eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).mono
        fun _ hy => ((he (u t)).2 _ hy).symm
    have hv' : ContDiffAt ℝ ∞ (N.inc ∘ v) z := by
      obtain ⟨w,hw,hw'⟩ := hv.value
      apply hw.congr_of_eventuallyEq
      filter_upwards [hw'] with t ht
      exact HolderSpace.ext fun p => ((ht p).trans (radial_coe _ _ _)).symm
    have h₁ := ih N hv hv'
    have h₂ : ContDiffAt ℝ ∞ (e ∘ u) z := by
      apply smooth_into_isometry N.compatible.subtypeₗᵢ
      apply (hc.prodMk h₁).congr_of_eventuallyEq
      exact Eventually.of_forall fun t => Prod.ext (he (u t)).1 rfl
    exact (e.symm.contDiff.contDiffAt.comp z h₂).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (e.symm_apply_apply (u t)).symm)

end PrescribedLp.Spherical
