import PrescribedLp.Theorem33

/-! # Dependence on the right hand side in Theorem 3.3 -/
open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {q A m M : ℝ} {β : ℝ≥0} {v g s : Ambient n → ℝ}


/-- For every candidate bound, even with v = 1 and positive constant g,
the unique solution of (3.2) may exceed the bound everywhere. -/
theorem theorem_3_3_counterexample (hk0 : 1 ≤ k) (hk : k < n) (hq : 1 < q)
    (δ C : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      (∃ s : Ambient n → ℝ, Smooth ∞ s ∧ Auxiliary k q (fun _ => 1) (fun _ => d) s) ∧
      ∀ s : Ambient n → ℝ, Auxiliary k q (fun _ => 1) (fun _ => d) s →
        (∀ x, ‖x‖ = 1 → C < s x) ∧ ¬ HolderBound 5 δ s C := by
  obtain ⟨a,d,_,hd,ha,h⟩ := auxiliary_no_data_independent_bound (Nat.ne_of_gt hk0) hk.le q C
  refine ⟨d,hd,⟨fun _ => a,fun _ _ => contDiffAt_const,h⟩,fun s hs => ?_⟩
  have he := h.unique hs hk.le (zero_lt_one.trans hq) (fun _ _ => one_pos) (fun _ _ => hd)
  have hl (x : Ambient n) (hx : ‖x‖ = 1) : C < s x := ha.trans_eq (he _ hx)
  refine ⟨hl,fun hb => ?_⟩
  obtain ⟨x,hx,_⟩ := sphere_max hs.1.1
  have hu := hb.1 0 (by norm_num) x hx
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hu
  exact (hl _ hx).not_ge ((le_abs_self _).trans hu)

end PrescribedLp
