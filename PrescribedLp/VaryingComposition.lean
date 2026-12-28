import PrescribedLp.VaryingLinear
import PrescribedLp.Composition

/-! # Smooth substitution in jets of arbitrary order -/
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

variable {G : Y → W}

theorem VariesOnSphere.after [FiniteDimensional ℝ Y] (h : VariesOnSphere α z A)
    (hG : ∀ᶠ t in 𝓝 z, ∀ p : RoundSphere n, SmoothNear G (A t p)) :
    VariesOnSphere α z (fun t => G ∘ A t) := by
  obtain ⟨g,hg,hg'⟩ := h
  have he : ∀ᶠ t in 𝓝 z, ∀ p : RoundSphere n, SmoothNear G (g t p) := by
    filter_upwards [hg',hG] with t ht ht' p
    rw [ht]
    exact ht' p
  refine ⟨compose G ∘ g,(compose_local he.self_of_nhds).1.comp z hg,?_⟩
  filter_upwards [he,hg'] with t ht ht' p
  exact ((compose_local ht).2 p).trans (congrArg G (ht' p))

def prolong (n : ℕ) (G : Y → W) (u : Y × (Ambient n →L[ℝ] Y)) :=
  fderiv ℝ G u.1 ∘L u.2

theorem prolong_smooth {u : Y × (Ambient n →L[ℝ] Y)} (hG : SmoothNear G u.1) :
    SmoothNear (prolong n G) u := by
  unfold SmoothNear
  filter_upwards [(continuousAt_fst (p:=u)).eventually hG] with y hy
  exact ((hy.fderiv_right (m:=∞) (by simp)).comp y contDiffAt_fst).clm_comp contDiffAt_snd

theorem after_class (h : Varies α z m A) (hα : 0 < α) (hα' : α ≤ 1)
    (hG : ∀ᶠ t in 𝓝 z, ∀ p : RoundSphere n, SmoothNear G (A t p)) :
    ∀ᶠ t in 𝓝 z, ClassOn m α (G ∘ A t) := by
  filter_upwards [h.regular,hG] with t ht ht' x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  exact HolderRegularAt.smooth_comp (NNReal.coe_pos.mpr hα) (NNReal.coe_le_coe.mpr hα')
    ((ht' p).self_of_nhds.of_le (by exact_mod_cast (show (m:ℕ∞)+1 ≤ ⊤ from le_top)))
    (ht x hx)

theorem Varies.after [FiniteDimensional ℝ Y] (h : Varies α z m A) (hα : 0 < α) (hα' : α ≤ 1)
    (hG : ∀ᶠ t in 𝓝 z, ∀ p : RoundSphere n, SmoothNear G (A t p)) :
    Varies α z m (fun t => G ∘ A t) := by
  induction m generalizing Y W with
  | zero => exact ⟨h.value.after hG,after_class h hα hα' hG⟩
  | succ m ih =>
    refine ⟨h.value.after hG,after_class h hα hα' hG,?_⟩
    have hh := (h.down hα').pair h.deriv hα hα'
    have h' := ih (G:=prolong n G) hh
      (hG.mono fun t ht p => prolong_smooth (ht p))
    apply h'.congr
    filter_upwards [h.regular,hG] with t ht ht' x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    have hg : SmoothNear G (A t x) := ht' p
    filter_upwards [(ht _ hx).cont.eventually (by simp),(ht _ hx).cont.continuousAt.eventually hg]
      with y hy hy'
    exact fderiv_comp _ (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))

end PrescribedLp.Spherical
