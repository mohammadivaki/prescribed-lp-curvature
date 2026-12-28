import PrescribedLp.EllipseRadius

/-! # Lemma 2.1 of Hu and Ivaki

The semiaxis in the direction of maximum support has length R/(2√(n+1)).
The other semiaxis has length between r/2 and r. For R ≤ 2r√(n+1)
the bound follows directly from r ≤ L at a minimum of the support function.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {n : ℕ} {h : Ambient n → ℝ} {p q x v : Ambient n}
  {A B L : ℝ}

set_option maxHeartbeats 580000

/-- The constant at the end of the proof on p. 4. -/
def constant (n : ℕ) : ℝ := 32 * (n + 1 : ℝ) / √27

theorem constant_pos (n : ℕ) : 0 < constant n := by unfold constant; positivity

theorem lemma_2_1 (hτ : RadiusBounds h L) (hh : ∀ x, ‖x‖ = 1 → ContinuousAt h x)
    (he : SymmetricData h) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < h p)
    (hm : ∀ x, ‖x‖ = 1 → h p ≤ h x) (hM : ∀ x, ‖x‖ = 1 → h x ≤ h q) :
    h q / h p ≤ √(n + 1 : ℝ) ∨ h q ^ 2 / h p ≤ constant n * L := by
  by_cases hs : h q = h p
  · left
    rw [hs,div_self hr.ne',Real.one_le_sqrt]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  right
  have hn : q ≠ p := fun e => hs (congrArg _ e)
  have ho : q ≠ -p := fun e => hs ((congrArg h e).trans (he p hp))
  obtain ⟨v,hv,hpv⟩ := unit_tangent_of_ne hp hq hn ho
  have ht := unit_tangent_of_ne hq hp hn.symm (fun e => ho (by rw [e,neg_neg]))
  have hL : h p ≤ L := by
    have hu := hτ p v hp hv hpv
    exact (le_add_of_nonneg_left (second_deriv_nonneg_at_min hp hv hpv hm hu.1)).trans hu.2.2
  have hL0 := hr.trans_le hL
  let A := h q ^ 2 / (4*(n + 1 : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have eq : 4*A*(n + 1 : ℝ) = h q ^ 2 := by unfold A; field_simp
  have hc : √27 * A ≤ 8*h p*L := by
    rcases le_or_gt A (h p ^ 2) with ha | ha
    · have h8 : √27 ≤ 8 := by
        apply Real.sqrt_le_iff.mpr
        norm_num
      linarith only [mul_le_mul_of_nonneg_right h8 hA,ha,mul_le_mul_of_nonneg_left hL hr.le]
    have hl (x : Ambient n) (hx : ‖x‖ = 1) : 4*A*⟪q,x⟫^2 ≤ h x^2 := by
      have hh' : 4*A ≤ h q ^ 2 := by linarith only [eq,mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) n)]
      exact (mul_le_mul_of_nonneg_right hh' (sq_nonneg _)).trans (axis_bound hτ he hq ht hM hx)
    obtain ⟨B,hB,x,hx,heq,hmin⟩ := contact hh hp hr hm ha hl
    have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB.1
    obtain ⟨htouch,hangle⟩ := ellipse_at_contact hτ hx hq (hr.trans_le (hm _ hx))
      hB0 (hB.2.trans_lt ha) (hl x hx) heq hmin
    exact radius_constant hB0 hB.2 hr hL0.le hangle htouch
  rw [constant,div_le_iff₀ hr,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [← eq]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n + 1 : ℝ))]

end PrescribedLp.ChouWang
