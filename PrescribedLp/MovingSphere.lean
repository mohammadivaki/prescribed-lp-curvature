import PrescribedLp.Pullback
import PrescribedLp.Evaluation

/-! # Differentiating the restriction to a moving sphere -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


def restrictLinear (n : ℕ) (hα : α ≤ 1) : Endom n →L[ℝ] H n α (Ambient n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R => HolderSpace.compLeftL R (normal n hα)
      map_add' := by intro R S; ext p; simp
      map_smul' := by intro t R; ext p; simp }

@[simp] theorem restrictLinear_apply (hα : α ≤ 1) (R : Endom n) (p : RoundSphere n) :
    restrictLinear n hα R p = R p := by
  change HolderSpace.compLeftL R (normal n hα) p = _
  rw [HolderSpace.compLeftL_apply,normal_apply]

def pullD (hα : α ≤ 1) :
    H n α (Ambient n →L[ℝ] Y) →L[ℝ] Endom n →L[ℝ] H n α Y :=
  ((ContinuousLinearMap.compL ℝ (Endom n) (H n α (Ambient n)) (H n α Y)).flip
    (restrictLinear n hα)) ∘L
      (ContinuousLinearMap.id ℝ (Ambient n →L[ℝ] Y)).compHolder₂

@[simp] theorem pullD_apply (hα : α ≤ 1) (v : H n α (Ambient n →L[ℝ] Y))
    (R : Endom n) (p : RoundSphere n) : pullD hα v R p = v p (R p) := by
  simp [pullD]

theorem holder_zero_of_higher (hβ : β ≤ 1)
    (hf : ∀ x, ‖x‖ = 1 → HolderRegularAt m β f x) :
    ∀ x, ‖x‖ = 1 → HolderRegularAt 0 β f x := by
  cases m with
  | zero => exact hf
  | succ m =>
    intro x hx
    apply HolderRegularAt.of_contDiff (NNReal.coe_le_coe.mpr hβ)
    exact (hf x hx).cont.of_le (by simp)

theorem pull_derivative_near (hα : α ≤ 1) (hαβ : α < β) (hβ : β ≤ 1)
    (hf : ∀ x, ‖x‖ = 1 → HolderRegularAt (m+1) β f x) :
    ∀ᶠ R in 𝓝 (1:Endom n),
      HasFDerivAt (pull hα f) (pullD hα (pull hα (fderiv ℝ f) R)) R := by
  have hh := holder_zero_of_higher hβ hf
  have hg := holder_zero_of_higher hβ (fun x hx => (hf x hx).deriv)
  have he := pull_near hα hαβ hh
  have he' := pull_near hα hαβ hg
  have hd : ∀ᶠ R in 𝓝 (1:Endom n), ∀ p : RoundSphere n, DifferentiableAt ℝ f (R p) := by
    have hc : Continuous (fun z : Endom n × RoundSphere n => z.1 z.2.val) :=
      continuous_fst.clm_apply continuous_snd.subtypeVal
    suffices ∀ᶠ R in 𝓝 (1:Endom n), ∀ p ∈ (univ : Set (RoundSphere n)),
        DifferentiableAt ℝ f (R p) from this.mono fun _ hr p => hr p trivial
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    apply hc.continuousAt.eventually
    exact ((hf _ (norm_sphere_point p)).cont.eventually (by simp)).mono fun _ hz =>
      hz.differentiableAt (by simp)
  have hpt : ∀ᶠ R in 𝓝 (1:Endom n), ∀ p : RoundSphere n,
      HasFDerivAt (fun S => pull hα f S p)
        (HolderSpace.evalCLM p ∘L pullD hα (pull hα (fderiv ℝ f) R)) R := by
    filter_upwards [he.eventually_nhds,he',hd] with R hR hR' hrd
    intro p
    have h₁ := (hrd p).hasFDerivAt.comp R (ContinuousLinearMap.apply ℝ (Ambient n) p.val).hasFDerivAt
    have h₂ : HolderSpace.evalCLM p ∘L pullD hα (pull hα (fderiv ℝ f) R) =
        fderiv ℝ f (R p) ∘L ContinuousLinearMap.apply ℝ (Ambient n) p.val := by
      ext S
      simp [hR' p]
    rw [h₂]
    exact h₁.congr_of_eventuallyEq (hR.mono fun S hS => hS p)
  have hc := (pull_holder_zero hα hαβ hg).cont
  obtain ⟨U,hU,hc'⟩ := contDiffAt_zero.mp hc
  filter_upwards [hpt.eventually_nhds,eventually_eventually_nhds.mpr hU] with R hR hu
  exact derivative_of_evaluations (L:=fun S => pullD hα (pull hα (fderiv ℝ f) S))
    ((pullD hα).continuous.continuousAt.comp (hc'.continuousAt hu)) hR


theorem pull_holder (hα : α ≤ 1) (hαβ : α < β) (hβ : β ≤ 1)
    (hf : ∀ x, ‖x‖ = 1 → HolderRegularAt m β f x) :
    HolderRegularAt m ((β:ℝ) - α) (pull hα f) 1 := by
  induction m generalizing Y with
  | zero => exact pull_holder_zero hα hαβ hf
  | succ m ih =>
    have hd := pull_derivative_near hα hαβ hβ hf
    have hg := ih (fun x hx => (hf x hx).deriv)
    have hpos : 0 < (β:ℝ) - α := sub_pos.mpr (NNReal.coe_lt_coe.mpr hαβ)
    have hle : (β:ℝ) - α ≤ 1 := (sub_le_self _ α.2).trans (NNReal.coe_le_coe.mpr hβ)
    have hc := HolderRegularAt.smooth_comp hpos hle
      ((pullD (n:=n) (Y:=Y) hα).contDiff.contDiffAt (n:=(m:WithTop ℕ∞)+1)) hg
    apply HolderRegularAt.of_deriv
    · exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hd,fun _ h => h⟩,hc.cont⟩
    · exact hc.congr (hd.mono fun _ hr => hr.fderiv)

end PrescribedLp.Spherical
