import PrescribedLp.Continuation
import PrescribedLp.ContinuationInterval
import PrescribedLp.SupportLinearization

/-! # Closedness for the prescribed exponent on p. 10 -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {α : ℝ≥0} {q δ : ℝ} {v g s : Ambient n → ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12

theorem Spherical.smooth_data_path (hv : Smooth 4 v) (t : ℝ) : Smooth 4 (blend v t) :=
  fun x hx => (contDiffAt_const.mul (hv x hx)).add contDiffAt_const

/-- Raising the regularity of an auxiliary solution on the sphere. -/
theorem Auxiliary.upgrade (h : Auxiliary k q v g s)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hv : Positive v) (hg : Positive g) (hv' : Smooth 4 v) (hg' : Smooth 4 g)
    (hs : Smooth 4 s) :
    ∃ w, Auxiliary k q v g w ∧ Ray w ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn 5 δ w := by
  obtain ⟨u,hu⟩ := smooth_value (α:=1) le_rfl (f:=s) (hs.lower (by norm_num))
  have he := h.replace_support (lift_regular u) (fun x hx => by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact ((lift_coe u p).trans (hu p)).symm)
  refine ⟨lift u,he,lift_ray u,?_⟩
  intro δ hδ hδ'
  let β : ℝ≥0 := ⟨1-δ,by linarith⟩
  have hβ : 0 < β := NNReal.coe_pos.mp (sub_pos.mpr hδ')
  have hβ' : β < (1:ℝ≥0) := NNReal.coe_lt_coe.mp (by
    change 1-δ < (1:ℝ)
    linarith)
  have h₃ : ClassOn (2+1) (1:ℝ≥0) v := ClassOn.of_smooth (by simp) hv'
  have h₄ : ClassOn (2+1) (1:ℝ≥0) g := ClassOn.of_smooth (by simp) hg'
  have hr := regularity_of_solution he hk0 hk hq hv hg hβ hβ'.le hβ' le_rfl h₃ h₄
  have hδeq : ((1:ℝ≥0):ℝ) - (β:ℝ) = δ := sub_sub_cancel 1 δ
  rwa [hδeq] at hr

def highParameters (k : ℕ) (q : ℝ) (α : ℝ≥0) (v g : Ambient n → ℝ) : Set unitInterval :=
  {t | ∃ s, ClassOn 5 α s ∧ Auxiliary k q (blend v t) (blend g t) s}

theorem highParameters_eq (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : Smooth 4 v) (hg' : Smooth 4 g) :
    highParameters k q α v g = parameters k q v g := by
  ext t
  constructor
  · rintro ⟨s,hs,he⟩
    exact ⟨s,fun _ hx => (hs _ hx).cont.of_le (by norm_num),he⟩
  · rintro ⟨s,hs,he⟩
    obtain ⟨w,hw,_,hr⟩ := he.upgrade hk0 hk (zero_lt_one.trans hq)
      (blend_pos hv t.prop) (blend_pos hg t.prop) (smooth_data_path hv' _)
      (smooth_data_path hg' _) hs
    exact ⟨w,hr α (NNReal.coe_pos.mpr hα) (NNReal.coe_lt_coe.mpr hα'),hw⟩

end PrescribedLp
