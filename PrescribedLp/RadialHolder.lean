import PrescribedLp.SphereJets

/-! # Hölder bounds for the radial extensions of the coefficients -/

open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Spherical

variable {α : ℝ≥0} {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x y : Ambient n} {U : Set (Ambient n)}

def outer (n : ℕ) := {x : Ambient n | 1/2 ≤ ‖x‖}

theorem outer_ne (hx : x ∈ outer n) : x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx)

theorem ball_outer (p : RoundSphere n) : ball (p : Ambient n) (2 * (1/4)) ⊆ outer n := by
  intro x hx
  have he := abs_le.mp (abs_norm_sub_norm_le x (p:Ambient n))
  rw [← dist_eq_norm,norm_sphere_point] at he
  rw [mem_ball] at hx
  show 1/2 ≤ ‖x‖
  linarith only [he.1,hx]

theorem inv_norm_le (hx : x ∈ outer n) : ‖x‖⁻¹ ≤ 2 :=
  (inv_le_comm₀ (norm_pos_iff.mpr (outer_ne hx)) (by norm_num)).mpr
    (by simpa only [one_div] using (show 1/2 ≤ ‖x‖ from hx))

theorem point_dist (hx : x ∈ outer n) (hy : y ∈ outer n) :
    dist (point x (outer_ne hx)) (point y (outer_ne hy)) ≤ 4 * dist x y := by
  let p := point x (outer_ne hx)
  let q := point y (outer_ne hy)
  have he : ‖x‖ * dist p q = ‖x - ‖x‖ • (q:Ambient n)‖ := by
    change ‖x‖ * dist (p:Ambient n) (q:Ambient n) = _
    rw [dist_eq_norm, ← show ‖‖x‖ • ((p:Ambient n) - (q:Ambient n))‖ =
      ‖x‖ * ‖(p:Ambient n) - (q:Ambient n)‖ by rw [norm_smul,Real.norm_eq_abs,abs_norm],
      smul_sub,show ‖x‖ • (p:Ambient n) = x from point_mul _]
  have hq : ‖y - ‖x‖ • (q:Ambient n)‖ = |‖y‖ - ‖x‖| := by
    have hh := norm_smul (‖y‖ - ‖x‖) (q:Ambient n)
    rw [sub_smul,show ‖y‖ • (q:Ambient n) = y from point_mul _,
      norm_sphere_point,mul_one,Real.norm_eq_abs] at hh
    exact hh
  have hh := norm_sub_le_norm_sub_add_norm_sub x y (‖x‖ • (q:Ambient n))
  rw [← he,hq,← dist_eq_norm] at hh
  have hv := abs_norm_sub_norm_le y x
  rw [← dist_eq_norm,dist_comm] at hv
  change dist p q ≤ _
  have hu : 1/2 * dist p q ≤ ‖x‖ * dist p q := mul_le_mul_of_nonneg_right hx dist_nonneg
  linarith only [hu,hh,hv]

theorem lift_holder (hα : α ≤ 1) (u : H n α Y) (hU : U ⊆ outer n) :
    HolderOnWith (4 * ‖u‖₊) α (radial 0 u) U := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  rw [radial_eq _ _ (outer_ne (hU hx)),radial_eq _ _ (outer_ne (hU hy)),
    pow_zero,pow_zero,one_smul,one_smul]
  apply (u.holderWith_nnnorm.dist_le _ _).trans
  have hp := Real.rpow_le_rpow dist_nonneg (point_dist (hU hx) (hU hy)) α.coe_nonneg
  rw [Real.mul_rpow (by norm_num) dist_nonneg] at hp
  have h4 : (4:ℝ) ^ (α:ℝ) ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show (α:ℝ) ≤ 1 from hα)
  push_cast
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp.trans
    (mul_le_mul_of_nonneg_right h4 (by positivity))) (by positivity)

theorem rpow_small (hα : α ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ≤ r ^ (α:ℝ) := by
  rcases hr.eq_or_lt with h | h
  · exact h.symm.le.trans (Real.rpow_nonneg hr _)
  simpa using Real.rpow_le_rpow_of_exponent_ge h hr' (show (α:ℝ) ≤ 1 from hα)

theorem weight_two (hα : α ≤ 1) (hx : x ∈ outer n) (hy : y ∈ outer n) :
    |‖x‖⁻¹^2 - ‖y‖⁻¹^2| ≤ 16 * dist x y ^ (α:ℝ) := by
  have h1 := inv_norm_le hx
  have h2 := inv_norm_le hy
  by_cases hd : dist x y ≤ 1
  · have hh : |‖x‖⁻¹ - ‖y‖⁻¹| ≤ 4 * dist x y := by
      have h := abs_norm_sub_norm_le y x
      rw [← dist_eq_norm,dist_comm] at h
      rw [inv_sub_inv (norm_ne_zero_iff.mpr (outer_ne hx)) (norm_ne_zero_iff.mpr (outer_ne hy)),
        abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖x‖ * ‖y‖),div_eq_mul_inv,mul_inv]
      rw [mul_comm 4]
      exact mul_le_mul h ((mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num))
        (by positivity) dist_nonneg
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹ + ‖y‖⁻¹)]
    have hi := mul_le_mul (show ‖x‖⁻¹ + ‖y‖⁻¹ ≤ 4 by linarith only [h1,h2]) hh
      (abs_nonneg _) (by norm_num)
    nlinarith only [hi,rpow_small hα dist_nonneg hd]
  · have hh := Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖x‖⁻¹, inv_nonneg.mpr (norm_nonneg y)],
      by nlinarith [sq_nonneg ‖y‖⁻¹,inv_nonneg.mpr (norm_nonneg x)]⟩

theorem rhs_holder (hα : α ≤ 1) (u : H n α Y) (hU : U ⊆ outer n) :
    HolderOnWith (32 * ‖u‖₊) α (radial 2 u) U := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  let v := radial 0 u
  have he (z) : radial 2 u z = ‖z‖⁻¹^2 • v z := by simp [v,radial]
  have hh := (lift_holder hα u hU).dist_le hx hy
  change dist (v x) (v y) ≤ _ at hh
  rw [dist_eq_norm] at hh
  have hm : ‖v y‖ ≤ ‖u‖ := by
    unfold v
    rw [radial_eq _ _ (outer_ne (hU hy)),pow_zero,one_smul]
    exact u.norm_apply_le _
  have h1 := pow_le_pow_left₀ (by positivity) (inv_norm_le (hU hx)) 2
  have h2 := weight_two hα (hU hx) (hU hy)
  rw [he,he,dist_eq_norm,show ‖x‖⁻¹^2 • v x - ‖y‖⁻¹^2 • v y =
      ‖x‖⁻¹^2 • (v x - v y) + (‖x‖⁻¹^2 - ‖y‖⁻¹^2) • v y by
    rw [smul_sub,sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  push_cast at hh ⊢
  exact (add_le_add (mul_le_mul h1 hh (norm_nonneg _) (by norm_num))
    (mul_le_mul h2 hm (norm_nonneg _) (by positivity))).trans_eq (by ring)

end PrescribedLp.Spherical
