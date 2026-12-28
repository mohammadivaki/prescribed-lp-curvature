import PrescribedLp.VaryingModels
import PrescribedLp.VaryingComposition

/-! # Restriction of a smoothly varying family to the unit sphere -/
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

open NormedSpace

theorem VariesOnSphere.normalize (h : VariesOnSphere α z A) :
    VariesOnSphere α z (fun t => A t ∘ NormedSpace.normalize) := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [hg'] with t ht p
  simp [NormedSpace.normalize,norm_sphere_point p,ht p]

theorem normalized_class (h : Varies α z m A) (hα : 0 < α) (hα' : α ≤ 1) :
    ∀ᶠ t in 𝓝 z, ClassOn m α (A t ∘ NormedSpace.normalize) := by
  filter_upwards [h.regular] with t ht x hx
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  have hr : ContDiffAt ℝ ((m:WithTop ℕ∞)+1) NormedSpace.normalize x :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  exact (ht _ (NormedSpace.norm_normalize hn)).comp (NNReal.coe_pos.mpr hα)
    (NNReal.coe_le_coe.mpr hα') (HolderRegularAt.of_contDiff (NNReal.coe_le_coe.mpr hα') hr)
      (Or.inr (hr.of_le (by simp)))

theorem Varies.normalize [FiniteDimensional ℝ Y] (h : Varies α z m A)
    (hα : 0 < α) (hα' : α ≤ 1) :
    Varies α z m (fun t => A t ∘ NormedSpace.normalize) := by
  induction m generalizing Y with
  | zero => exact ⟨h.value.normalize,normalized_class h hα hα'⟩
  | succ m ih =>
    refine ⟨h.value.normalize,normalized_class h hα hα',?_⟩
    let N := (NormedSpace.normalize : Ambient n → Ambient n)
    have hN (y : Ambient n) (hy : y ≠ 0) : ContDiffAt ℝ ∞ N y :=
      ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
    have hc : ClassOn m α (fderiv ℝ N) :=
      ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα') fun x hx =>
        (hN x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).fderiv_right
          (by exact_mod_cast (show (m:ℕ∞)+1+1 ≤ ⊤ from le_top))
    have hh := (ih h.deriv).pair (Varies.const hα hα' z hc) hα hα'
    let G (u : (Ambient n →L[ℝ] Y) × (Ambient n →L[ℝ] Ambient n)) := u.1 ∘L u.2
    have hd : ContDiff ℝ ∞ G := contDiff_fst.clm_comp contDiff_snd
    apply (hh.after (G:=G) hα hα' (Eventually.of_forall fun _ _ =>
      Eventually.of_forall fun _ => hd.contDiffAt)).congr
    filter_upwards [h.regular] with t ht x hx
    filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
    exact fderiv_comp _ ((ht _ (norm_normalize hy)).cont.differentiableAt (by simp))
      ((hN _ hy).differentiableAt (by simp))

theorem Varies.restrict {A : Z → Ambient n → ℝ} (h : Varies α z m A)
    (M : HolderModel n m 0 α ℝ) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ g : Z → M.E, ContDiffAt ℝ ∞ g z ∧ ∀ᶠ t in 𝓝 z, ∀ p : RoundSphere n,
      M.inc (g t) p = A t p := by
  choose! g hg using fun t (ht : ClassOn m α (A t)) => M.realize hα hα' ht
  have he := h.regular.mono hg
  refine ⟨g,Varies.model M hα hα' ?_,he⟩
  apply (h.normalize hα hα').congr
  filter_upwards [he] with t ht x hx
  filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
  rw [radial_eq _ _ hy,pow_zero,one_smul,ht]
  rfl

end PrescribedLp.Spherical
