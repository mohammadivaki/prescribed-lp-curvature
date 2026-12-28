import PrescribedLp.VaryingJets

/-! # Products and linear maps of families of Hölder functions -/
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
variable {A : Z → Ambient n → Y} {B : Z → Ambient n → W}

theorem VariesOnSphere.linear (h : VariesOnSphere α z A) (L : Y →L[ℝ] W) :
    VariesOnSphere α z (fun t => L ∘ A t) := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨HolderSpace.compLeftL L ∘ g,(HolderSpace.compLeftL L).contDiff.contDiffAt.comp z hg,?_⟩
  filter_upwards [hg'] with t ht p
  exact congrArg L (ht p)

theorem VariesOnSphere.pair (h : VariesOnSphere α z A) (h' : VariesOnSphere α z B) :
    VariesOnSphere α z (fun t x => (A t x,B t x)) := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨f,hf,hf'⟩ := h'
  refine ⟨fun t => HolderSpace.prodMkL (g t,f t),
    HolderSpace.prodMkL.contDiff.contDiffAt.comp z (hg.prodMk hf),?_⟩
  filter_upwards [hg',hf'] with t ht ht' p
  simp [ht,ht']

theorem Varies.linear (h : Varies α z m A) (hα : 0 < α) (hα' : α ≤ 1) (L : Y →L[ℝ] W) :
    Varies α z m (fun t => L ∘ A t) := by
  have hc : ∀ᶠ t in 𝓝 z, ClassOn m α (L ∘ A t) := h.regular.mono fun _ ht x hx =>
    HolderRegularAt.smooth_comp (NNReal.coe_pos.mpr hα) (NNReal.coe_le_coe.mpr hα')
      L.contDiff.contDiffAt (ht _ hx)
  induction m generalizing Y W with
  | zero => exact ⟨h.value.linear L,hc⟩
  | succ m ih =>
    let T := ContinuousLinearMap.compL ℝ (Ambient n) Y W L
    have hd : ∀ᶠ t in 𝓝 z, ∀ x : Ambient n, ‖x‖ = 1 →
        fderiv ℝ (L ∘ A t) =ᶠ[𝓝 x] T ∘ fderiv ℝ (A t) := by
      filter_upwards [h.regular] with t ht x hx
      filter_upwards [(ht _ hx).cont.eventually (by simp)] with y hy
      exact (L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hr : ∀ᶠ t in 𝓝 z, ClassOn m α (T ∘ fderiv ℝ (A t)) :=
      (hc.and hd).mono fun _ ht x hx => (ht.1 x hx).deriv.congr (ht.2 _ hx).symm
    exact ⟨h.value.linear L,hc,(ih h.deriv T hr).congr hd⟩

theorem Varies.pair (h : Varies α z m A) (h' : Varies α z m B)
    (hα : 0 < α) (hα' : α ≤ 1) :
    Varies α z m (fun t x => (A t x,B t x)) := by
  induction m generalizing Y W with
  | zero =>
    exact ⟨h.value.pair h'.value,(h.regular.and h'.regular).mono fun _ ht x hx =>
      (ht.1 x hx).prod (ht.2 x hx)⟩
  | succ m ih =>
    refine ⟨h.value.pair h'.value,(h.regular.and h'.regular).mono fun _ ht x hx =>
      (ht.1 x hx).prod (ht.2 x hx),?_⟩
    let T : ((Ambient n →L[ℝ] Y) × (Ambient n →L[ℝ] W)) →L[ℝ] (Ambient n →L[ℝ] Y × W) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
    apply ((ih h.deriv h'.deriv).linear hα hα' T).congr
    filter_upwards [h.regular,h'.regular] with t ht ht' x hx
    filter_upwards [(ht _ hx).cont.eventually (by simp),(ht' _ hx).cont.eventually (by simp)]
      with y hy hy'
    exact (hy.differentiableAt (by simp)).fderiv_prodMk (hy'.differentiableAt (by simp))

end PrescribedLp.Spherical
