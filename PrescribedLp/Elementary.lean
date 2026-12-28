import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The two conventions for elementary symmetric functions in §§1–3 -/

open Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ}

/-- The unnormalized elementary symmetric function from §2. -/
def elem (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, a i

/-- The elementary symmetric function of the principal curvatures, in terms of the radii. -/
def curvature (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  elem k (fun i => (r i)⁻¹)

theorem elem_pos {r : Fin n → ℝ} (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    0 < elem k r :=
  sum_pos (fun I _ => prod_pos fun i _ => hr i)
    (powersetCard_nonempty.mpr (by simpa using hk))

theorem curvature_pos {r : Fin n → ℝ} (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    0 < curvature k r := elem_pos hk (fun i => inv_pos.mpr (hr i))

theorem elem_const (n k : ℕ) (c : ℝ) :
    elem k (fun _ : Fin n => c) = (n.choose k : ℝ) * c ^ k := by
  unfold elem
  rw [sum_congr rfl (g := fun _ => c ^ k) (fun I hI => by
    rw [prod_const, (mem_powersetCard.mp hI).2])]
  simp [card_powersetCard]

theorem curvature_const (n k : ℕ) (c : ℝ) :
    curvature k (fun _ : Fin n => c) = (n.choose k : ℝ) / c ^ k := by
  unfold curvature
  rw [elem_const, inv_pow, div_eq_mul_inv]

theorem elem_scale (k : ℕ) (c : ℝ) (r : Fin n → ℝ) :
    elem k (fun i => c * r i) = c ^ k * elem k r := by
  unfold elem
  rw [mul_sum]
  refine sum_congr rfl (fun I hI => ?_)
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hI).2]

theorem curvature_scale (k : ℕ) (c : ℝ) (r : Fin n → ℝ) :
    curvature k (fun i => c * r i) = curvature k r / c ^ k := by
  unfold curvature
  simp only [mul_inv]
  rw [elem_scale, inv_pow, div_eq_mul_inv, mul_comm]

theorem elem_top (r : Fin n → ℝ) : elem n r = ∏ i, r i := by
  have he : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [elem, he]

/-- Passing to the complementary set of indices proves the curvature quotient on p. 3. -/
theorem curvature_quotient {r : Fin n → ℝ} (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    curvature k r = elem (n - k) r / elem n r := by
  apply (eq_div_iff (elem_pos le_rfl hr).ne').mpr
  rw [elem_top, curvature, elem, elem, sum_mul]
  refine sum_nbij' (fun I => Iᶜ) (fun I => Iᶜ) ?_ ?_ (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _) ?_
  · intro I hI
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hI).2]⟩
  · intro I hI
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hI).2, Nat.sub_sub_self hk]⟩
  · intro I _
    have hi : 0 < ∏ i ∈ I, r i := prod_pos fun i _ => hr i
    rw [prod_inv_distrib, ← prod_mul_prod_compl I r, inv_mul_cancel_left₀ hi.ne']

theorem eq_1_1_iff_2_1 {r : Fin n → ℝ} (hk : k ≤ n) (hr : ∀ i, 0 < r i)
    (s f p : ℝ) :
    f * s ^ (p - 1) * curvature k r = 1 ↔
      elem n r / elem (n-k) r = s ^ (p - 1) * f := by
  have ht := elem_pos (k := n) le_rfl hr
  have hb := elem_pos (Nat.sub_le n k) hr
  rw [curvature_quotient hk hr, ← mul_div_assoc, div_eq_iff ht.ne', one_mul,
    div_eq_iff hb.ne', mul_comm f, eq_comm]

theorem curvature_anti {a b : Fin n → ℝ} (k : ℕ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) : curvature k b ≤ curvature k a := by
  unfold curvature elem
  refine sum_le_sum (fun I _ => prod_le_prod₀ (fun i _ =>
    (inv_pos.mpr ((ha i).trans_le (hab i))).le) ?_)
  intro i _
  exact (inv_le_inv₀ ((ha i).trans_le (hab i)) (ha i)).mpr (hab i)

/-- The normalized quotient to the power 1/k in (3.2). -/
def speed (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  ((n.choose k : ℝ) / curvature k r) ^ (k : ℝ)⁻¹

theorem choose_pos (hk : k ≤ n) : 0 < (n.choose k : ℝ) := by
  exact_mod_cast Nat.choose_pos hk

theorem speed_pos {r : Fin n → ℝ} (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    0 < speed k r := Real.rpow_pos_of_pos (div_pos (choose_pos hk) (curvature_pos hk hr)) _

theorem speed_pow {r : Fin n → ℝ} (hk : k ≤ n) (hk0 : k ≠ 0) (hr : ∀ i, 0 < r i) :
    speed k r ^ k = (n.choose k : ℝ) / curvature k r :=
  Real.rpow_inv_natCast_pow (div_pos (choose_pos hk) (curvature_pos hk hr)).le hk0

theorem speed_const (hk : k ≤ n) (hk0 : k ≠ 0) {a : ℝ} (ha : 0 < a) :
    speed k (fun _ : Fin n => a) = a := by
  unfold speed
  rw [curvature_const, div_div_cancel₀ (choose_pos hk).ne',
    Real.pow_rpow_inv_natCast ha.le hk0]

theorem speed_mono {a b : Fin n → ℝ} (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) : speed k a ≤ speed k b := by
  have hb i := (ha i).trans_le (hab i)
  apply Real.rpow_le_rpow (div_pos (choose_pos hk) (curvature_pos hk ha)).le _
    (by positivity)
  exact div_le_div_of_nonneg_left (choose_pos hk).le
    (curvature_pos hk hb) (curvature_anti k ha hab)

end PrescribedLp
