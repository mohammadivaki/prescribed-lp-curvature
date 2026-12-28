import PrescribedLp.ClassicalTrace

/-! # Proposition 2.3 starting from a classical C² solution -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

/-- The bounds are independent of any higher derivative of the solution.
For C⁴ support functions the trace is differentiated at its maximum.
For C² support functions we pass the same inequality to the limit. -/
theorem Trace.classical_estimates (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpk : p < k + 1)
    (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ f s : Ambient n → ℝ, Field f a M → Ray s →
      Prescribed k p f s → Smooth 3 s ∧ Estimates s B := by
  obtain ⟨B,hB,hest⟩ := estimates_from_trace hk0 hk hp hpk ha hM
  refine ⟨B,hB,fun f s hf hr h => ?_⟩
  have hp' : Positive f := fun _ hx => ha.trans_le (hf.lower _ hx)
  by_cases hd : Smooth 4 s
  · have hs : Smooth 3 s := hd.lower (by norm_num)
    exact ⟨hs,hest _ _ (field_range hf) hf.smooth hs h
      (trace_at_max_smooth hk0 hk hp' (extend_homogeneous _)
        (fun _ hx => extend_regular hx (hd _ hx)) (extend_prescribed h) hf.smooth)⟩
  have h₂ : Smooth 2 s := fun x hx => hr.smooth x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  obtain ⟨hc,he,V,G,S,hh⟩ := h.regularization hk0 hk hp hpk hp' hf.smooth h₂
  have hs : Smooth 3 s := fun x hx => (hc hr (1/2) (by norm_num) (by norm_num) x hx).cont
  exact ⟨hs,hest _ _ (field_range hf) hf.smooth hs h (hh.trace hk0 hk h hp' hf.smooth h₂ he)⟩

end PrescribedLp
