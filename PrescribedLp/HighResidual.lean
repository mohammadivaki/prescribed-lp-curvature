import PrescribedLp.HighInputs

/-! # The nonlinear map from C⁵ to C³ with the same Hölder exponent -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient
variable {n k : ℕ} {α : ℝ≥0} {q : ℝ}
  {v g s : Ambient n → ℝ}
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 1800

variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
variable {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}
  {R : (F.E × F.E) × E.E → F.E} {u : E.E} {d : F.E × F.E}

/-- Near an admissible triple, R is the left side minus the right side of
(3.2). The map `residual` used for the lower spaces has the opposite sign. -/
def ResidualAt (k : ℕ) (q : ℝ) (i : E.E →L[ℝ] C2 n α) (hα' : α ≤ 1)
    (R : (F.E × F.E) × E.E → F.E) (z : (F.E × F.E) × E.E) :=
  ∀ᶠ y in 𝓝 z, F.inc (R y) = -residual k q hα' (lowInput E F i y)

theorem higher_residual (hi : ∀ w, value (i w) = E.inc w)
    (hk : k ≤ n) (q : ℝ) (hα : 0 < α) (hα' : α ≤ 1)
    (h : Admissible (lowInput E F i z)) :
    ∃ R, ContDiffAt ℝ ∞ R z ∧ ResidualAt E F k q i hα' R z := by
  have ha := (lowInput E F i).continuous.continuousAt.eventually (h.nearby hα)
  have hc : ∀ᶠ y in 𝓝 z, ∀ p : RoundSphere n, SmoothNear (speedAt k) (highBlock E F y p) := by
    filter_upwards [ha] with y hy p
    rw [highBlock_apply E F hi hα']
    exact hy.speed_smooth hk hα' p
  have hd : ∀ᶠ y in 𝓝 z, ∀ p : RoundSphere n, SmoothNear (power q) (highScalars E F y p) := by
    filter_upwards [ha] with y hy p
    rw [highScalars_apply E F hi]
    exact hy.power_smooth q p
  have h₁ := (highBlock_varies E F hα hα' z).after hα hα' hc
  have h₂ := (highScalars_varies E F hα hα' z).after hα hα' hd
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _
  have hv := (h₁.pair h₂ hα hα').linear hα hα' L
  obtain ⟨R,hR,he⟩ := hv.restrict F hα hα'
  refine ⟨R,hR,?_⟩
  unfold ResidualAt
  filter_upwards [ha,he] with y hy hy'
  apply HolderSpace.ext
  intro p
  rw [hy' p]
  change speedAt k (highBlock E F y p) - power q (highScalars E F y p) =
    -(residual k q hα' (lowInput E F i y) p)
  rw [highBlock_apply E F hi hα',highScalars_apply E F hi,hy.residual_apply hk q,
    neg_sub,blocks_apply,scalars_apply]
  rfl

theorem ResidualAt.derivative {hα' : α ≤ 1} (h : ResidualAt E F k q i hα' R z)
    (hk : k ≤ n) (ha : Admissible (lowInput E F i z)) (hR : DifferentiableAt ℝ R z)
    (y : (F.E × F.E) × E.E) :
    F.inc (fderiv ℝ R z y) =
      -(fderiv ℝ (residual k q hα') (lowInput E F i z) (lowInput E F i y)) := by
  have hd := (ha.smooth hk q hα').differentiableAt (by simp)
  have he := ((hd.hasFDerivAt.comp z (lowInput E F i).hasFDerivAt).neg).congr_of_eventuallyEq
    (f₁:=F.inc ∘ R) h
  have he' := (F.inc.hasFDerivAt.comp z hR.hasFDerivAt).unique he
  exact DFunLike.congr_fun he' y

theorem ResidualAt.partial {hα' : α ≤ 1} (h : ResidualAt E F k q i hα' R z)
    (hk : k ≤ n) (ha : Admissible (lowInput E F i z)) (hR : DifferentiableAt ℝ R z)
    (w : E.E) :
    F.inc (fderiv ℝ R z (0,w)) = (-partialSupport k q hα' (lowInput E F i z)) (i w) := by
  have hz : lowInput E F i (0,w) = (0,i w) := by
    simp only [lowInput_apply,Prod.fst_zero,Prod.snd_zero,map_zero]
    rfl
  rw [h.derivative E F hk ha hR,hz]
  rfl

end PrescribedLp.Spherical
