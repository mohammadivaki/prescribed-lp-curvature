import PrescribedLp.SymmetricRatio
import PrescribedLp.ConcaveSpeed

/-! # Concavity of the elementary symmetric mean of the radii -/

open Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {a b : Fin n → ℝ} {s : Finset (Fin n)}
set_option maxHeartbeats 650000

def symmetricMean (k : ℕ) (a : Fin n → ℝ) :=
  (elem k a / (n.choose k : ℝ)) ^ (k : ℝ)⁻¹

namespace SymmetricMean

theorem positive (hk : k ≤ n) (ha : ∀ i, 0 < a i) : 0 < symmetricMean k a :=
  Real.rpow_pos_of_pos (div_pos (elem_pos hk ha) (choose_pos hk)) _

theorem power (hk₀ : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) :
    symmetricMean k a ^ k = elem k a / (n.choose k : ℝ) :=
  Real.rpow_inv_natCast_pow (div_pos (elem_pos hk ha) (choose_pos hk)).le hk₀.ne'

theorem homogeneous (hk₀ : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) {t : ℝ} (ht : 0 < t) :
    symmetricMean k (t • a) = t * symmetricMean k a := by
  change symmetricMean k (fun i => t * a i) = _
  rw [symmetricMean, elem_scale, mul_div_assoc, Real.mul_rpow (by positivity)
    (div_pos (elem_pos hk ha) (choose_pos hk)).le, Real.pow_rpow_inv_natCast ht.le hk₀.ne']
  rfl

theorem average (w : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ j ∈ range k, 0 < w j) (he : ∏ j ∈ range k, w j = d ^ k) :
    k * d ≤ ∑ j ∈ range k, w j := by
  have hp (j) (hj : j ∈ range k) := div_pos (hw j hj) hd
  have hl := sum_le_sum (s:=range k) (fun j hj => Real.log_le_sub_one_of_pos (hp j hj))
  rw [← Real.log_prod (fun j hj => (hp j hj).ne'),prod_div_distrib,he,prod_const,card_range,
    div_self (pow_pos hd k).ne',Real.log_one,sum_sub_distrib,← sum_div] at hl
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hl
  exact (le_div_iff₀ hd).mp (sub_nonneg.mp hl)

theorem compare (hk₀ : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    k * (symmetricMean k a / symmetricMean k b) ≤
      ∑ j ∈ range k, ratio univ j a / ratio univ j b := by
  have he : k ≤ (univ : Finset (Fin n)).card := by simpa using hk
  apply average _ (div_pos (positive hk ha) (positive hk hb))
  · intro j hj
    have hj' := (mem_range.mp hj).trans_le he
    exact div_pos (ratio_pos hj' ha) (ratio_pos hj' hb)
  rw [prod_div_distrib,prod_ratio he ha,prod_ratio he hb,e_univ,e_univ,div_pow,
    power hk₀ hk ha,power hk₀ hk hb,div_div_div_cancel_right₀ (choose_pos hk).ne']

theorem add (hk₀ : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    symmetricMean k a + symmetricMean k b ≤ symmetricMean k (a+b) := by
  have hc (i) : 0 < (a+b) i := add_pos (ha i) (hb i)
  have he : k ≤ (univ : Finset (Fin n)).card := by simpa using hk
  have h := add_le_add (compare hk₀ hk ha hc) (compare hk₀ hk hb hc)
  rw [← mul_add,← add_div,← sum_add_distrib] at h
  have hu := h.trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun j hj => by
    have hj' := (mem_range.mp hj).trans_le he
    rw [← add_div,div_le_one (ratio_pos hj' hc)]
    exact ratio_add hj' ha hb)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hu
  exact (div_le_one (positive hk hc)).mp
    (le_of_mul_le_mul_left (by simpa only [mul_one] using hu) (by exact_mod_cast hk₀ : (0:ℝ) < k))

theorem concave (hk₀ : 0 < k) (hk : k ≤ n) : ConcaveSpeed (n:=n) (symmetricMean k) := by
  refine ⟨fun _ ha => positive hk ha,?_,?_,fun _ ha _ ht => homogeneous hk₀ hk ha ht,
    cone_convex n,?_⟩
  · rw [symmetricMean,elem_const,one_pow,mul_one,div_self (choose_pos hk).ne',Real.one_rpow]
  · intro r _ σ
    have he : elem k (r ∘ σ) = elem k r := by
      unfold elem
      conv_rhs => rw [← map_univ_equiv σ,powersetCard_map,sum_map]
      exact sum_congr rfl fun I _ => (prod_map I σ.toEmbedding r).symm
    rw [symmetricMean,symmetricMean,he]
  intro r hr s hs t u ht hu htu
  rcases ht.eq_or_lt with rfl|ht'
  · simp only [zero_add] at htu
    simp [htu]
  rcases hu.eq_or_lt with rfl|hu'
  · simp only [add_zero] at htu
    simp [htu]
  simp only [smul_eq_mul,← homogeneous hk₀ hk hr ht',← homogeneous hk₀ hk hs hu']
  exact add hk₀ hk (fun i => mul_pos ht' (hr i)) (fun i => mul_pos hu' (hs i))

end SymmetricMean

end PrescribedLp
