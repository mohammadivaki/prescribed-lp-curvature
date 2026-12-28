import PrescribedLp.Homotopy

/-! # The equation at a fixed point of the logarithmic homotopy -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

variable {w : Even n α}

theorem Problem.exp_fixed (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : homotopy k q d t w = w) (x : Ambient n) (hx : ‖x‖ = 1) :
    lift (solution k q d t w) x = Real.exp (read n α w x) := by
  have he := h.rep_log ht w x hx
  rw [hw] at he
  rw [← he,Real.exp_log ((h.solution_aux ht w).1.2.1 x hx)]

theorem Problem.fixed (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : homotopy k q d t w = w) :
    Auxiliary k q (lift (solution k q d t w)) (blend g t) (lift (solution k q d t w)) :=
  (h.solution_aux ht w).1.replace_v (h.exp_fixed ht hw)

end PrescribedLp.Spherical

namespace PrescribedLp
open PrescribedLp.Gradient Trace EK

variable {n : ℕ} {s : Ambient n → ℝ} {A : ℝ}

theorem Trace.Estimates.auxiliary (h : Estimates s A) (hs : Smooth 2 s) :
    AuxiliaryEstimates s s A := by
  intro x hx
  obtain ⟨hl,hu,hg,hd⟩ := h x hx
  refine ⟨hl,hu,fun y hy ho => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hd y hy ho
  refine ⟨?_,hc,ha,hb⟩
  rw [first,(PrescribedLp.Gradient.along_arc ((hs x hx).differentiableAt two_ne_zero) y).deriv,
    ← sphericalGradient_pair _ ho]
  exact (abs_real_inner_le_norm _ _).trans (by rwa [hy,mul_one])

end PrescribedLp
