import PrescribedLp.Height
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin

/-! # Lower bounds for the principal radii in Proposition 2.3 and Corollary 3.2 -/

open Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {r : Fin n → ℝ} {a b d D L p q : ℝ} {v f s : Ambient n → ℝ}
  {x : Ambient n}

/-- Newton–Maclaurin applied to the principal curvatures, in the normalization of §3. -/
theorem speed_pow_dim_le_det (hk0 : k ≠ 0) (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    speed k r ^ n ≤ ∏ i, r i := by
  let c := fun i => (r i)⁻¹
  have hm := Multiset.esymm_div_choose_pow_le_pow_of_nonneg
    ((univ : Finset (Fin n)).val.map c) hk (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (inv_pos.mpr (hr i)).le)
  simp only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin,
    Nat.choose_self, Nat.cast_one, div_one, esymm_map_val] at hm
  change elem n c ^ k ≤ (curvature k r / (n.choose k : ℝ)) ^ n at hm
  rw [elem_top, show (∏ i, c i) = (∏ i, r i)⁻¹ from prod_inv_distrib _,
    inv_pow, ← inv_div (n.choose k : ℝ) (curvature k r), ← speed_pow hk hk0 hr,
    inv_pow, pow_right_comm] at hm
  have hp := prod_pos (s := univ) (fun i _ => hr i)
  have hs := speed_pos hk hr
  exact (pow_le_pow_iff_left₀ (by positivity) hp.le hk0).mp
    ((inv_le_inv₀ (by positivity) (by positivity)).mp hm)

/-- In an upper bounded cone, a positive lower bound for the determinant
controls every principal radius. -/
theorem radii_lower (hk0 : k ≠ 0) (hk : k ≤ n) (hr : ∀ i, 0 < r i)
    (hu : ∀ i, r i ≤ L) (ha : 0 ≤ a) (hs : a ≤ speed k r) (i : Fin n) :
    a ^ n / L ^ (n-1) ≤ r i := by
  have hL := (hr i).trans_le (hu i)
  apply (div_le_iff₀ (by positivity)).mpr
  apply (pow_le_pow_left₀ ha hs n).trans
  apply (speed_pow_dim_le_det hk0 hk hr).trans
  rw [← prod_erase_mul _ _ (mem_univ i), mul_comm (r i)]
  apply mul_le_mul_of_nonneg_right _ (hr i).le
  simpa [prod_const, card_erase_of_mem] using
    (prod_le_prod₀ (s := univ.erase i) (fun j _ => (hr j).le) (fun j _ => hu j))

theorem Auxiliary.corollary_3_2 (hs : Auxiliary k q v f s)
    (hk0 : k ≠ 0) (hk : k ≤ n) (hq : 0 < q) (ha : 0 < a) (hd : 0 < d)
    (hv : ∀ x, ‖x‖ = 1 → v x ∈ Set.Icc a b)
    (hf : ∀ x, ‖x‖ = 1 → f x ∈ Set.Icc d D)
    (hx : ‖x‖ = 1) (hr : HasRadii x (radiiForm s v x) r) (hu : ∀ i, r i ≤ L) :
    ∀ i, ((a^2 / D) * d / b) ^ n / L ^ (n-1) ≤ r i := by
  obtain ⟨r',hr',hp,hF⟩ := hs.2.2 x hx
  obtain rfl := hr'.unique hr
  have hb := (ha.trans_le (hv x hx).1).trans_le (hv x hx).2
  have hD := (hd.trans_le (hf x hx).1).trans_le (hf x hx).2
  apply radii_lower hk0 hk hp hu (by positivity)
  rw [hF]
  refine div_le_div₀ (mul_nonneg (Real.rpow_nonneg (hs.2.1 x hx).le _)
    (hd.trans_le (hf x hx).1).le) ?_ (ha.trans_le (hv x hx).1) (hv x hx).2
  have he := Real.rpow_le_rpow (by positivity)
    (hs.height hk0 hk hq ha hd hv hf hx).1 hq.le
  rw [Real.rpow_inv_rpow (by positivity) hq.ne'] at he
  exact mul_le_mul he (hf x hx).1 hd.le (Real.rpow_nonneg (hs.2.1 x hx).le _)

theorem Prescribed.radii_lower_bound (hs : Prescribed k p f s) (hk0 : k ≠ 0)
    (hk : k ≤ n) (hp : 1 < p) (hf : Positive f) (hx : ‖x‖ = 1)
    (hr : HasRadii x (radiiForm s s x) r) (hu : ∀ i, r i ≤ L)
    (ha : 0 < a) (hd : 0 < d) (has : a ≤ s x) (hdf : d ≤ f x) :
    ∀ i, (a ^ ((p-1) / (k:ℝ)) * ((n.choose k : ℝ) * d) ^ (k : ℝ)⁻¹) ^ n /
      L ^ (n-1) ≤ r i := by
  obtain ⟨r',hr',hpos,hF⟩ :=
    ((prescribed_iff_auxiliary hk0 hk hf hs.2.2.1).mp hs).2.2 x hx
  obtain rfl := hr'.unique hr
  have hc := choose_pos hk
  have h := hs.2.1 x hx
  apply radii_lower hk0 hk hpos hu (by positivity)
  rw [hF, exponent, Real.rpow_add h, Real.rpow_one, mul_right_comm,
    mul_div_cancel_right₀ _ h.ne', rootDatum]
  exact mul_le_mul (Real.rpow_le_rpow ha.le has (by positivity))
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hdf hc.le)
      (by positivity)) (by positivity) (by positivity)

end PrescribedLp
