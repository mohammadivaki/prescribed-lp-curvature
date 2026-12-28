import PrescribedLp.TraceRadii
import PrescribedLp.Lemma21

/-!
# The maximum of the trace in Proposition 2.3

Write `a = (p-1)/k`, `b = f^(1/k)`, `G = |∇s|²`, `D = ⟨∇s,∇b⟩/b` and
`E = Δb/b`. At a maximum of `T = Δs + n s` we use `Δ(s^a b) ≤ n s^a b`.
-/

noncomputable section

namespace PrescribedLp.Trace

open Real

variable {n : ℕ} {a s T G D E B C β γ r R e m M : ℝ}

/-- Coefficient of `s` in the estimate of `T` at a maximum. -/
def coefficient (n : ℕ) (a B : ℝ) : ℝ := ((n : ℝ) * (1+a) + B) / a + B^2

theorem coefficient_nonneg (n : ℕ) (ha : 0 < a) (hB : 0 ≤ B) :
    0 ≤ coefficient n a B := by unfold coefficient; positivity

theorem young (hG : 0 ≤ G) (hD : D^2 ≤ B^2 * G) :
    -(G + B^2 * s^2) ≤ 2*s*D := by
  rcases hG.eq_or_lt with rfl | hG
  · have hd : D = 0 := by nlinarith
    rw [hd]
    linarith only [show 0 ≤ B^2 * s^2 by positivity]
  apply le_of_mul_le_mul_right _ hG
  linarith only [sq_nonneg (G + s*D), mul_le_mul_of_nonneg_left hD (sq_nonneg s)]

/-- The weighted second derivative inequality at the maximum of the trace. -/
theorem estimate_at_maximum (ha : 0 < a) (hs : 0 < s) (hG : 0 ≤ G)
    (hD : D^2 ≤ B^2 * G) (hE : -B ≤ E)
    (hΔ : a*(T/s - n) + a*(a-1)*G/s^2 + 2*a*D/s + E ≤ n) :
    T ≤ coefficient n a B * s + 2 * G / s := by
  unfold coefficient
  have hh : a * (T*s - n*s^2) + a*(a-1)*G + 2*a*D*s + E*s^2 ≤ n*s^2 := by
    have := mul_le_mul_of_nonneg_right hΔ (sq_nonneg s)
    field_simp at this
    linarith only [this]
  field_simp
  linarith only [hh, mul_le_mul_of_nonneg_left (young (s := s) hG hD) ha.le,
    mul_le_mul_of_nonneg_right hE (sq_nonneg s), mul_nonneg (sq_nonneg a) hG]

/-- At the point of maximum trace, Lemma 2.2 bounds the gradient contribution. -/
theorem gradient_term (hr : 0 < r) (hrs : r ≤ s) (hsR : s ≤ R)
    (hβ : 0 ≤ β) (hγ : γ ≤ 1) (hg : (s^2 + G) / s^γ ≤ β * R^(2-γ)) :
    G / s ≤ β * R * (R/r)^(1-γ) := by
  have hs := hr.trans_le hrs
  have hR := hs.trans_le hsR
  have h1 := (div_le_iff₀ (rpow_pos_of_pos hs γ)).mp hg
  have h2 : G ≤ β * R^(2-γ) * s^γ := by linarith [sq_nonneg s]
  calc
    G/s ≤ (β * R^(2-γ) * s^γ)/s := div_le_div_of_nonneg_right h2 hs.le
    _ = β * R^(2-γ) * s^(γ-1) := by rw [Real.rpow_sub_one hs.ne', mul_div_assoc]
    _ ≤ β * R^(2-γ) * r^(γ-1) := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hr hrs (sub_nonpos.mpr hγ)) (by positivity)
    _ = β * R * (R/r)^(1-γ) := by
      rw [show 2-γ = (1-γ)+1 by ring, rpow_add_one hR.ne',
          show γ-1 = -(1-γ) by ring, rpow_neg hr.le, div_rpow hR.le hr.le]
      ring

theorem trace_bound (hr : 0 < r) (hrs : r ≤ s) (hsR : s ≤ R)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hγ : γ ≤ 1)
    (hg : (s^2 + G) / s^γ ≤ β * R^(2-γ)) (ht : T ≤ C*s + 2 * G / s) :
    T ≤ (C+2*β) * R * (R/r)^(1-γ) := by
  have hR := hr.trans_le (hrs.trans hsR)
  have he := one_le_rpow ((one_le_div hr).mpr (hrs.trans hsR)) (sub_nonneg.mpr hγ)
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hC hR.le)
  rw [mul_div_assoc] at ht
  linarith only [ht, gradient_term hr hrs hsR hβ hγ hg, h1,
    mul_le_mul_of_nonneg_left hsR hC]

/-- An upper bound for the ratio of the circumradius and the inradius. -/
def ratio (n : ℕ) (C β γ : ℝ) : ℝ :=
  max (√(n + 1 : ℝ)) ((ChouWang.constant n * (C + 2*β)) ^ γ⁻¹)

theorem ratio_pos (n : ℕ) (C β γ : ℝ) : 0 < ratio n C β γ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem ratio_bound (hr : 0 < r) (hrR : r ≤ R)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hcw : R/r ≤ √(n + 1 : ℝ) ∨ R^2/r ≤ ChouWang.constant n * T)
    (ht : T ≤ (C+2*β) * R * (R/r)^(1-γ)) :
    R/r ≤ ratio n C β γ := by
  rcases hcw with hcw | hcw
  · exact le_max_of_le_left hcw
  have hn := ChouWang.constant_pos n
  have hR := hr.trans_le hrR
  have hpos := div_pos hR hr
  apply le_max_of_le_right
  refine (le_rpow_inv_iff_of_pos hpos.le (by positivity) hγ).mpr ?_
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hpos (1-γ))
  rw [← rpow_add hpos, add_sub_cancel, rpow_one]
  rw [div_le_iff₀ hr]
  apply le_of_mul_le_mul_left _ hR
  linarith only [(div_le_iff₀ hr).mp hcw, mul_le_mul_of_nonneg_left ht (mul_nonneg hn.le hr.le)]

/-- Uniform support bounds from (2.2). The parameters `m` and `M` include
the factor `n.choose k` for the unnormalized elementary symmetric functions. -/
def lower (n : ℕ) (m e C β γ : ℝ) : ℝ := m ^ e⁻¹ / ratio n C β γ

def upper (n : ℕ) (M e C β γ : ℝ) : ℝ := ratio n C β γ * M ^ e⁻¹

def upperTrace (n : ℕ) (M e C β γ : ℝ) : ℝ :=
  (C+2*β) * upper n M e C β γ * ratio n C β γ ^ (1-γ)

theorem lower_pos (n : ℕ) (e C β γ : ℝ) (hm : 0 < m) : 0 < lower n m e C β γ :=
  div_pos (rpow_pos_of_pos hm _) (ratio_pos n _ _ _)

theorem upper_pos (n : ℕ) (e C β γ : ℝ) (hM : 0 < M) : 0 < upper n M e C β γ :=
  mul_pos (ratio_pos n _ _ _) (rpow_pos_of_pos hM _)

theorem upperTrace_pos (n : ℕ) (e γ : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) (hM : 0 < M) :
    0 < upperTrace n M e C β γ :=
  mul_pos (mul_pos (by positivity) (upper_pos n _ _ _ _ hM))
    (rpow_pos_of_pos (ratio_pos n _ _ _) _)

/-- Closing the estimates in Proposition 2.3. Here `s` and `G` are evaluated
at a maximum of the trace, and `e = k + 1 - p`. -/
theorem bounds (hr : 0 < r) (hrs : r ≤ s) (hsR : s ≤ R)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (he : 0 < e) (hm : 0 < m) (hmR : m ≤ R^e) (hrM : r^e ≤ M)
    (hcw : R/r ≤ √(n + 1 : ℝ) ∨ R^2/r ≤ ChouWang.constant n * T) (hg : (s^2 + G) / s^γ ≤ β * R^(2-γ))
    (ht : T ≤ C*s + 2 * G / s) :
    lower n m e C β γ ≤ r ∧ R ≤ upper n M e C β γ ∧ T ≤ upperTrace n M e C β γ := by
  have hR := hr.trans_le (hrs.trans hsR)
  have hM := (rpow_pos_of_pos hr e).trans_le hrM
  have htrace := trace_bound hr hrs hsR hC hβ hγ' hg ht
  have hratio := ratio_bound hr (hrs.trans hsR) hC hβ hγ hcw htrace
  have hh := (div_le_iff₀ hr).mp hratio
  have hupper : R ≤ upper n M e C β γ :=
    hh.trans (mul_le_mul_of_nonneg_left
      ((le_rpow_inv_iff_of_pos hr.le hM.le he).mpr hrM) (ratio_pos n _ _ _).le)
  refine ⟨?_, hupper, htrace.trans ?_⟩
  · rw [lower, div_le_iff₀ (ratio_pos n _ _ _), mul_comm r]
    exact ((rpow_inv_le_iff_of_pos hm.le hR.le he).mpr hmR).trans hh
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hupper (by positivity))
      (rpow_le_rpow (div_pos hR hr).le hratio (sub_nonneg.mpr hγ'))
      (by positivity) (mul_nonneg (by positivity) (upper_pos n _ _ _ _ hM).le)

end PrescribedLp.Trace
