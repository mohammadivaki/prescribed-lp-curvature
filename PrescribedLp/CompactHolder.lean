import PrescribedLp.HolderGraph

/-! # Compact inclusions between the Hölder spaces on the sphere -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient
variable {n m j : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 1800

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
theorem compact_pair {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Z → W} {b : Z → V} (ha : IsCompactOperator a) (hb : IsCompactOperator b) :
    IsCompactOperator (fun z => (a z,b z)) := by
  have he : (fun z => (a z,b z)) =
      ContinuousLinearMap.inl ℝ W V ∘ a + ContinuousLinearMap.inr ℝ W V ∘ b := by
    funext z
    simp
  rw [he]
  exact (ha.clm_comp _).add (hb.clm_comp _)

theorem compact_value (M : HolderModel n m j α Y) (L : Z →L[ℝ] M.E)
    (hα : 0 < α) (hab : α < β) (hb : β ≤ 1)
    (h : ∀ z, ClassOn m β (radial j (M.inc (L z)))) :
    IsCompactOperator (M.inc ∘ L) := by
  let I : H n β Y →L[ℝ] H n α Y := HolderSpace.inclusionL hab.le
  have hi : Function.Injective I := fun _ _ he => HolderSpace.ext
    fun p => congrArg (fun u : H n α Y => u p) he
  have he (z) : ∃ w, I w = (M.inc ∘L L) z := by
    obtain ⟨w,hw⟩ := (h z).field (hα.trans hab) hb
    exact ⟨w,HolderSpace.ext fun p => (hw p).trans (radial_coe _ _ _)⟩
  obtain ⟨A,hA⟩ := graph_factor (M.inc ∘L L) I hi he
  have hi' : IsCompactOperator I := HolderSpace.isCompactOperator_inclusionL hab
  rw [show M.inc ∘ L = I ∘ A from funext fun z => (hA z).symm]
  exact hi'.comp_clm A

theorem HolderModel.compact_into (M : HolderModel n m j α Y) (L : Z →L[ℝ] M.E)
    (hα : 0 < α) (hab : α < β) (hb : β ≤ 1)
    (h : ∀ z, ClassOn m β (radial j (M.inc (L z)))) : IsCompactOperator L := by
  induction m generalizing j Y with
  | zero =>
    have hs : Function.Surjective M.inc := fun g =>
      (M.range_iff g).mpr (class_zero_radial hα (hab.le.trans hb) _ _)
    let e := ContinuousLinearEquiv.ofBijective M.inc (LinearMap.ker_eq_bot.mpr M.injective)
      (LinearMap.range_eq_top.mpr hs)
    have hc := (compact_value M L hα hab hb h).clm_comp e.symm.toContinuousLinearMap
    rwa [show e.symm.toContinuousLinearMap ∘ M.inc ∘ L = L from
      funext fun z => e.symm_apply_apply (L z)] at hc
  | succ m ih =>
    let N := HolderModel.ofOrder n hα (hab.le.trans hb) m (j+1) (Ambient n →L[ℝ] Y)
    obtain ⟨e,he⟩ := M.decompose N hα (hab.le.trans hb)
    let A := N.compatible.subtypeL ∘L e.toContinuousLinearMap ∘L L
    let B := ContinuousLinearMap.snd ℝ _ _ ∘L A
    have hc : IsCompactOperator B := by
      apply ih N B
      intro z x hx
      exact (h z x hx).deriv.congr
        ((eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).mono
          fun _ hy => ((he (L z)).2 _ hy).symm)
    have ha : IsCompactOperator A := by
      rw [show ⇑A = (fun z => ((M.inc ∘ L) z,B z)) from
        funext fun z => Prod.ext (he (L z)).1 rfl]
      exact compact_pair (compact_value M L hα hab hb h) hc
    have hd : IsCompactOperator (e ∘ L) :=
      ha.codRestrict (fun z => (e (L z)).property) N.closed
    have hi := hd.clm_comp e.symm.toContinuousLinearMap
    rwa [show e.symm.toContinuousLinearMap ∘ e ∘ L = L from
      funext fun z => e.symm_apply_apply (L z)] at hi

end PrescribedLp.Spherical
