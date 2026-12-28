import PrescribedLp.Elementary
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The linearization in principal directions (pp. 5–7) -/

open Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {r : Fin n → ℝ}

/-- The logarithmic derivatives of the unnormalized quotient in Lemma 2.2. -/
def logWeight (k : ℕ) (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
    if i ∈ I then (∏ j ∈ I, (r j)⁻¹) / r i else 0) / curvature k r

theorem logWeight_pos (hk0 : 0 < k) (hk : k ≤ n) (hr : ∀ i, 0 < r i) (i : Fin n) :
    0 < logWeight k r i := by
  obtain ⟨I, hi, hI, hc⟩ := exists_subsuperset_card_eq
    (subset_univ ({i} : Finset (Fin n))) (n := k) (by rw [card_singleton]; exact hk0) (by simpa using hk)
  apply div_pos _ (curvature_pos hk hr)
  apply sum_pos'
  · intro J _
    split
    · exact (div_pos (prod_pos fun j _ => inv_pos.mpr (hr j)) (hr i)).le
    · exact le_rfl
  · refine ⟨I, mem_powersetCard.mpr ⟨hI,hc⟩, ?_⟩
    rw [ite_eq_left (hi (mem_singleton_self _))]
    exact div_pos (prod_pos fun j _ => inv_pos.mpr (hr j)) (hr i)

theorem logWeight_nonneg (hk : k ≤ n) (hr : ∀ i, 0 < r i) (i : Fin n) :
    0 ≤ logWeight k r i := by
  apply div_nonneg _ (curvature_pos hk hr).le
  apply sum_nonneg
  intro I _
  split
  · exact (div_pos (prod_pos fun j _ => inv_pos.mpr (hr j)) (hr i)).le
  · exact le_rfl

theorem logWeight_sum (hk : k ≤ n) (hr : ∀ i, 0 < r i) (w : Fin n → ℝ) :
    curvature k r * (∑ i, logWeight k r i * w i) =
    ∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
      (∏ j ∈ I, (r j)⁻¹) * ∑ i ∈ I, w i / r i := by
  have hc := (curvature_pos hk hr).ne'
  simp only [logWeight, mul_sum, ← mul_assoc, mul_div_cancel₀ _ hc, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [ite_mul, zero_mul, div_mul_eq_mul_div, mul_div_assoc]
  rw [sum_ite_mem, univ_inter]

theorem logWeight_euler (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    ∑ i, logWeight k r i * r i = k := by
  apply mul_left_cancel₀ (curvature_pos hk hr).ne'
  rw [logWeight_sum hk hr, curvature, elem, sum_mul]
  refine sum_congr rfl fun I hI => ?_
  simp [fun i => div_self (hr i).ne', (mem_powersetCard.mp hI).2]

theorem inverse_product_deriv {a : ℝ → Fin n → ℝ} {w : Fin n → ℝ} {t : ℝ}
    (hr : ∀ i, 0 < a t i) (hd : ∀ i, HasDerivAt (fun z => a z i) (w i) t)
    (I : Finset (Fin n)) :
    HasDerivAt (fun z => ∏ i ∈ I, (a z i)⁻¹)
      (-((∏ i ∈ I, (a t i)⁻¹) * ∑ i ∈ I, w i / a t i)) t := by
  induction I using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const t (1 : ℝ))
  | @insert i I hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    convert ((hd i).fun_inv (hr i).ne').fun_mul ih using 1
    have := (hr i).ne'
    field_simp
    ring

theorem curvature_deriv (k : ℕ) {a : ℝ → Fin n → ℝ} {w : Fin n → ℝ} {t : ℝ}
    (hk : k ≤ n) (hr : ∀ i, 0 < a t i) (hd : ∀ i, HasDerivAt (fun z => a z i) (w i) t) :
    HasDerivAt (fun z => curvature k (a z))
      (-(curvature k (a t)) * ∑ i, logWeight k (a t) i * w i) t := by
  rw [neg_mul, logWeight_sum hk hr, ← sum_neg_distrib]
  exact HasDerivAt.fun_sum (u := (univ : Finset (Fin n)).powersetCard k) (fun I _ => inverse_product_deriv hr hd I)

end PrescribedLp
