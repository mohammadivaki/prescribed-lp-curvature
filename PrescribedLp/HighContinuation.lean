import PrescribedLp.HighPath
import PrescribedLp.HighClosed

/-! # The method of continuity in Theorem 3.3 -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {α : ℝ≥0} {q δ : ℝ} {v g s : Ambient n → ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12

/-- The set I on p. 10 is both open and closed in [0,1] and contains zero. -/
theorem eq_3_3_interval (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : Smooth 4 v) (hg' : Smooth 4 g) :
    initialInterval (highParameters k q α v g) = Set.univ := by
  refine initialInterval_all ?_ (highParameters_closed hk0 hk hq hα hα' hv hg hv' hg')
    (highParameters_open hk0 hk hq hα hα' hv hg hv' hg')
  refine ⟨fun _ => 1,
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα'.le) (fun _ _ => contDiffAt_const),?_⟩
  simpa using auxiliary_start (n:=n) hk0.ne' hk q

/-- At every t in [0,1], the same solution of (3.3) works for all exponents. -/
theorem eq_3_3_all (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hv : Positive v) (hg : Positive g) (hv' : Smooth 4 v) (hg' : Smooth 4 g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ s, Auxiliary k q (blend v t) (blend g t) s ∧ Ray s ∧
      (∀ w, Auxiliary k q (blend v t) (blend g t) w → ∀ x, ‖x‖ = 1 → s x = w x) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn 5 δ s := by
  obtain ⟨α,hα,hα'⟩ := exists_between (zero_lt_one : (0:ℝ≥0) < 1)
  have he := eq_3_3_interval hk0 hk hq hα hα' hv hg hv' hg'
  let a : unitInterval := ⟨t,ht⟩
  have ha : a ∈ initialInterval (highParameters k q α v g) := by rw [he]; trivial
  obtain ⟨s,hs,hs'⟩ := ha a le_rfl
  have hvp := blend_pos hv ht
  have hgp := blend_pos hg ht
  have hq' := zero_lt_one.trans hq
  obtain ⟨w,hw,hr,hc⟩ := hs'.upgrade hk0 hk hq' hvp hgp
    (smooth_data_path hv' _) (smooth_data_path hg' _) (fun _ hx => (hs _ hx).cont.of_le (by norm_num))
  exact ⟨w,hw,hr,fun _ h => hw.unique h hk hq' hvp hgp,hc⟩

end PrescribedLp
