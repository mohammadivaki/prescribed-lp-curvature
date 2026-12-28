import PrescribedLp.Weights
import Mathlib.Analysis.Convex.Birkhoff

/-! # Concavity of the normalized quotient in Proposition 2.3 and Proposition 3.1

We compare the reciprocal products on each set of k indices. After scaling
to a common level set, summing proves the supporting hyperplane inequality.
Birkhoff's theorem handles changes of orthonormal frame.
-/

open Finset Matrix
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {a b : Fin n → ℝ}

theorem curvature_perm (k : ℕ) (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    curvature k (b ∘ σ) = curvature k b := by
  unfold curvature elem
  conv_rhs => rw [← map_univ_equiv σ, powersetCard_map, sum_map]
  refine sum_congr rfl fun I _ => ?_
  exact (prod_map I σ.toEmbedding (fun i => (b i)⁻¹)).symm

theorem product_support (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (I : Finset (Fin n)) :
    ((I.card : ℝ)+1) * (∏ i ∈ I, (a i)⁻¹) ≤
      (∏ i ∈ I, (a i)⁻¹) * (∑ i ∈ I, b i / a i) + (∏ i ∈ I, (b i)⁻¹) := by
  let t (i : Fin n) := b i / a i
  have ht (i) : 0 < t i := div_pos (hb i) (ha i)
  have hp := prod_pos (s := I) (fun i _ => ht i)
  have hs : ∑ i ∈ I, Real.log (t i) ≤ (∑ i ∈ I, t i) - I.card := by
    simpa [sum_sub_distrib] using sum_le_sum (s := I) (fun i _ => Real.log_le_sub_one_of_pos (ht i))
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, Real.log_prod (fun i _ => (ht i).ne')] at hl
  have h : (I.card : ℝ)+1 ≤ (∑ i ∈ I, t i) + (∏ i ∈ I, t i)⁻¹ := by linarith
  have H := mul_le_mul_of_nonneg_right h
    (prod_pos (s := I) (fun i _ => inv_pos.mpr (ha i))).le
  rw [add_mul (∑ i ∈ I, t i), mul_comm (∑ i ∈ I, t i), ← prod_inv_distrib, ← prod_mul_distrib] at H
  have hi (i) : (t i)⁻¹ * (a i)⁻¹ = (b i)⁻¹ := by
    dsimp [t]
    have := (ha i).ne'
    have := (hb i).ne'
    field_simp
  simpa only [hi] using H

theorem support_same_level (hk : k ≤ n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : curvature k a = curvature k b) : (k : ℝ) ≤ ∑ i, logWeight k a i * b i := by
  have H : ((k:ℝ)+1) * curvature k a ≤
      curvature k a * (∑ i, logWeight k a i * b i) + curvature k b := by
    rw [logWeight_sum hk ha,curvature,curvature,elem,elem,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro I hI
    simpa only [(mem_powersetCard.mp hI).2] using product_support ha hb I
  rw [← h] at H
  apply le_of_mul_le_mul_left _ (curvature_pos hk ha)
  linarith

theorem curvature_speed_ratio (hk0 : k ≠ 0) (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    curvature k a = curvature k (fun i => speed k a / speed k b * b i) := by
  rw [curvature_scale, div_pow, speed_pow hk hk0 ha, speed_pow hk hk0 hb]
  have := choose_pos hk
  have := curvature_pos hk ha
  have := curvature_pos hk hb
  field_simp

def speedWeight (k : ℕ) (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (speed k a / k) * logWeight k a i

theorem speed_support (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) : speed k b ≤ ∑ i, speedWeight k a i * b i := by
  have hA := speed_pos hk ha
  have hB := speed_pos hk hb
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk0
  have H := support_same_level hk ha (fun i => mul_pos (div_pos hA hB) (hb i))
    (curvature_speed_ratio hk0.ne' hk ha hb)
  simp_rw [mul_left_comm (logWeight k a _) (speed k a / speed k b)] at H
  rw [← mul_sum] at H
  simp only [speedWeight, mul_assoc, ← mul_sum]
  field_simp at H ⊢
  linarith

theorem speed_euler (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) :
    ∑ i, speedWeight k a i * a i = speed k a := by
  simp only [speedWeight, mul_assoc, ← mul_sum, logWeight_euler hk ha]
  exact div_mul_cancel₀ _ (by positivity)

theorem speed_support_frame (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    speed k b ≤ ∑ i, speedWeight k a i * (M *ᵥ b) i := by
  obtain ⟨w, hw, hsum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.permMatrix_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ σ, w σ * speed k b := by rw [← sum_mul, hsum, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun σ _ => ?_
      have he : speed k (b ∘ σ) = speed k b := by simp only [speed, curvature_perm]
      have h := speed_support hk0 hk ha (b := b ∘ σ) (fun i => hb (σ i))
      rw [he] at h
      refine (mul_le_mul_of_nonneg_left h (hw σ)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem speed_diagonal_majorant (hk0 : 0 < k) (hk : k ≤ n)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (P : Fin n → Fin n → ℝ) (row : ∀ i, ∑ j, P i j ^ 2 = 1)
    (col : ∀ j, ∑ i, P i j ^ 2 = 1)
    (d : Fin n → ℝ) (hd : ∀ i, d i = ∑ j, P i j ^ 2 * b j) :
    speed k b ≤ ∑ i, speedWeight k a i * d i := by
  let M := Matrix.of (fun i j => P i j ^ 2)
  have hM : M ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _, row, col⟩
  rw [show d = M *ᵥ b from funext hd]
  exact speed_support_frame hk0 hk ha hb hM

theorem speedWeight_pos (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) (i : Fin n) :
    0 < speedWeight k a i :=
  mul_pos (div_pos (speed_pos hk ha) (by positivity)) (logWeight_pos hk0 hk ha i)

/-- The supporting plane lies above the value at the identity. -/
theorem sum_speedWeight_ge_one (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) :
    1 ≤ ∑ i, speedWeight k a i := by
  simpa only [speed_const hk hk0.ne' one_pos,mul_one] using
    speed_support hk0 hk ha (b := fun _ => 1) (fun _ => one_pos)

end PrescribedLp
