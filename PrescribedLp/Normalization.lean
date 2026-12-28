import PrescribedLp.Sphere

/-! # Normalizations and the fixed point equation (pp. 8–12) -/

noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {p q : ℝ} {f g s v : Ambient n → ℝ}

def exponent (k : ℕ) (p : ℝ) : ℝ := (p - 1) / k + 1

/-- The factor compensates for both the normalization on p. 8 and the kth root. -/
def rootDatum (k : ℕ) (f : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  ((n.choose k : ℝ) * f x) ^ (k : ℝ)⁻¹

theorem exponent_bounds (hk0 : 0 < k) (hp : 1 < p) (hpk : p < k + 1) :
    1 < exponent k p ∧ exponent k p < 2 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast hk0
  have h := (div_lt_one hk).mpr (show p - 1 < k by linarith)
  unfold exponent
  constructor <;> linarith [div_pos (sub_pos.mpr hp) hk]

theorem rootDatum_positive (hk : k ≤ n) (hf : Positive f) : Positive (rootDatum k f) :=
  fun x hx => Real.rpow_pos_of_pos (mul_pos (choose_pos hk) (hf x hx)) _

theorem rootDatum_symmetric (k : ℕ) (hf : SymmetricData f) : SymmetricData (rootDatum k f) := by
  intro x hx
  simp only [rootDatum, hf x hx]

theorem fixed_rhs_pow (hk0 : k ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    (a ^ (exponent k p) * b ^ (k : ℝ)⁻¹ / a) ^ k = a ^ (p-1) * b := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  rw [exponent, Real.rpow_add ha, Real.rpow_one, mul_right_comm,
    mul_div_cancel_right₀ _ ha.ne', mul_pow, Real.rpow_inv_natCast_pow hb.le hk0,
    ← Real.rpow_mul_natCast ha.le, div_mul_cancel₀ _ hk]

theorem fixed_iff (hk0 : k ≠ 0) (hk : k ≤ n) {x : Ambient n}
    (hs : 0 < s x) (hf : 0 < f x) (p : ℝ) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    speed k r = s x ^ (exponent k p) * rootDatum k f x / s x ↔
      f x * s x ^ (p-1) * curvature k r = 1 := by
  have hc := choose_pos hk
  have hm := curvature_pos hk hr
  have he : 0 < s x ^ (exponent k p) * rootDatum k f x / s x :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos (mul_pos hc hf) _)) hs
  rw [← pow_left_inj₀ (speed_pos hk hr).le he.le hk0, speed_pow hk hk0 hr,
    rootDatum, fixed_rhs_pow hk0 hs (mul_pos hc hf), div_eq_iff hm.ne']
  constructor
  · intro h
    apply mul_left_cancel₀ hc.ne'
    calc
      _ = s x ^ (p-1) * ((n.choose k : ℝ) * f x) * curvature k r := by ring
      _ = _ := by rw [← h, mul_one]
  · intro h
    calc
      _ = (n.choose k : ℝ) * (f x * s x ^ (p-1) * curvature k r) := by rw [h, mul_one]
      _ = _ := by ring

/-- For even s, the fixed point equation for (3.2) is precisely (1.1). -/
theorem prescribed_iff_auxiliary (hk0 : k ≠ 0) (hk : k ≤ n) (hf : Positive f)
    (hs : SymmetricData s) :
    Prescribed k p f s ↔ Auxiliary k (exponent k p) s (rootDatum k f) s := by
  constructor
  · rintro ⟨hc, hpos, _, h⟩
    refine ⟨hc,hpos,fun x hx => ?_⟩
    obtain ⟨r, hr, hR, he⟩ := h x hx
    exact ⟨r,hr,hR,(fixed_iff hk0 hk (hpos x hx) (hf x hx) p hR).mpr he⟩
  · rintro ⟨hc,hpos,h⟩
    refine ⟨hc,hpos,hs,fun x hx => ?_⟩
    obtain ⟨r, hr, hR, he⟩ := h x hx
    exact ⟨r,hr,hR,(fixed_iff hk0 hk (hpos x hx) (hf x hx) p hR).mp he⟩

theorem prescribed_of_log_fixed (hk0 : k ≠ 0) (hk : k ≤ n) (hf : Positive f)
    {w : Ambient n → ℝ} (hw : SymmetricData w)
    (h : Auxiliary k (exponent k p) (Real.exp ∘ w) (rootDatum k f) s)
    (hfix : ∀ x, ‖x‖ = 1 → Real.log (s x) = w x) :
    Prescribed k p f s := by
  have he (x : Ambient n) (hx : ‖x‖ = 1) : (Real.exp ∘ w) x = s x := by
    rw [Function.comp_apply, ← hfix x hx, Real.exp_log (h.2.1 x hx)]
  have hs : SymmetricData s := fun x hx => by
    rw [← he (-x) (by rwa [norm_neg]), ← he x hx, Function.comp_apply,
      Function.comp_apply, hw x hx]
  apply (prescribed_iff_auxiliary hk0 hk hf hs).mpr
  refine ⟨h.1,h.2.1,fun x hx => ?_⟩
  obtain ⟨r, hr, hR, hF⟩ := h.2.2 x hx
  rw [he x hx] at hF
  exact ⟨r,hr.congr (by intros; simp only [radiiForm, he x hx]),hR,hF⟩

theorem auxiliary_constant (hk0 : k ≠ 0) (hk : k ≤ n) {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : b = a ^ q * d / b) :
    Auxiliary k q (fun _ : Ambient n => b) (fun _ => d) (fun _ => a) := by
  refine ⟨regular_const _ _, fun _ _ => ha, fun x hx => ?_⟩
  exact ⟨fun _ => b, HasRadii.constant_function hx a _, fun _ => hb,
    (speed_const hk hk0 hb).trans he⟩

theorem auxiliary_start (hk0 : k ≠ 0) (hk : k ≤ n) (q : ℝ) :
    Auxiliary k q (fun _ : Ambient n => 1) (fun _ => 1) (fun _ => 1) :=
  auxiliary_constant hk0 hk one_pos one_pos (by simp)

/-- The bound in Theorem 3.3 cannot be independent of the datum, even for v = 1. -/
theorem auxiliary_no_data_independent_bound (hk0 : k ≠ 0) (hk : k ≤ n) (q C : ℝ) :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ C < a ∧
      Auxiliary k q (fun _ : Ambient n => 1) (fun _ => d) (fun _ => a) := by
  obtain ⟨a,ha⟩ := exists_gt (max C 0)
  have ha0 := (le_max_right C 0).trans_lt ha
  have hq := Real.rpow_pos_of_pos ha0 q
  exact ⟨a,(a ^ q)⁻¹,ha0,inv_pos.mpr hq,(le_max_left C 0).trans_lt ha,
    auxiliary_constant hk0 hk ha0 one_pos (by rw [mul_inv_cancel₀ hq.ne',div_one])⟩

/-- The radius for a constant datum in the unnormalized convention of §1. -/
def roundRadius (n k : ℕ) (p f : ℝ) := ((n.choose k : ℝ) * f) ^ ((k : ℝ) + 1 - p)⁻¹

theorem round_prescribed (hk : k ≤ n) (hpk : p < k + 1) {d : ℝ} (hd : 0 < d) :
    Prescribed k p (fun _ : Ambient n => d) (fun _ => roundRadius n k p d) := by
  let a := roundRadius n k p d
  have hc := mul_pos (choose_pos hk) hd
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have hne : (k : ℝ) + 1 - p ≠ 0 := by linarith
  have he : a ^ ((k : ℝ) + 1 - p) = (n.choose k : ℝ) * d :=
    Real.rpow_inv_rpow hc.le hne
  refine ⟨regular_const _ _, fun _ _ => ha, fun _ _ => rfl, fun x hx =>
    ⟨fun _ => a, HasRadii.constant_function hx a _, fun _ => ha, ?_⟩⟩
  change d * a ^ (p-1) * curvature k (fun _ : Fin n => a) = 1
  rw [curvature_const, ← mul_div_assoc, div_eq_iff (pow_pos ha k).ne', one_mul]
  calc
    _ = a ^ (p-1) * ((n.choose k : ℝ) * d) := by ring
    _ = a ^ k := by
      rw [← he, ← Real.rpow_add ha, show p-1 + (↑k + 1 - p) = (k:ℝ) by ring,
        Real.rpow_natCast]

end PrescribedLp
