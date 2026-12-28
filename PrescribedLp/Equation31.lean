import PrescribedLp.Comparison
import PrescribedLp.Isotropic
import PrescribedLp.Round

/-! # The constant datum in (3.1)

We use the unnormalized elementary symmetric functions as in (2.1).
After division by the radius of the round solution, the equation is
the initial fixed point equation of §3. No symmetry assumption enters
the uniqueness proof.
-/

open Filter Metric Topology Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient

variable {n k : ℕ} {R d p q : ℝ} {f s : Ambient n → ℝ}
set_option maxHeartbeats 550000

theorem Auxiliary.normalize_fixed (hs : Auxiliary k q s f s)
    (hk0 : k ≠ 0) (hk : k ≤ n) (hR : 0 < R)
    (hf : ∀ x, ‖x‖ = 1 → R = R ^ q * f x / R) :
    Auxiliary k q (fun x => R⁻¹ * s x) (fun _ => 1) (fun x => R⁻¹ * s x) := by
  have ha := inv_pos.mpr hR
  refine ⟨⟨fun x hx => continuousAt_const.mul (hs.1.1 x hx),
    fun x u hx hu ho => contDiffAt_const.mul (hs.1.2 x u hx hu ho)⟩,
    fun x hx => mul_pos ha (hs.2.1 x hx),fun x hx => ?_⟩
  obtain ⟨r,hr,hpos,he⟩ := hs.2.2 x hx
  have hr' : HasRadii x (fun u => R⁻¹ * radiiForm s s x u) (fun i => R⁻¹ * r i) := by
    simpa using hr.affine ha 0
  refine ⟨_,hr'.congr ?_,fun i => mul_pos ha (hpos i),?_⟩
  · intro u hu ho
    unfold radiiForm
    change R⁻¹ * (deriv (deriv (s ∘ ChouWang.arc x u)) 0 + s x) =
      deriv (deriv (fun t => R⁻¹ * (s ∘ ChouWang.arc x u) t)) 0 + R⁻¹ * s x
    rw [deriv_const_mul_field',deriv_const_mul_field,mul_add]
  · have hsx := hs.2.1 x hx
    have hrq := Real.rpow_pos_of_pos hR q
    have hd : f x = R * R / R ^ q := by
      rw [eq_div_iff hrq.ne',mul_comm]
      exact ((eq_div_iff hR.ne').mp (hf x hx)).symm
    rw [speed_scale hk hk0 hpos ha,he,hd,Real.mul_rpow ha.le hsx.le,Real.inv_rpow hR.le]
    field_simp

/-- Uniqueness for the constant right-hand side of (3.1). -/
theorem eq_3_1_constant (hk0 : 1 ≤ k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hd : 0 < d) (hs : Regular s) (hpos : Positive s)
    (hs3 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (he : ∀ x, ‖x‖ = 1 → ∃ r : Fin n → ℝ, HasRadii x (radiiForm s s x) r ∧
      (∀ i, 0 < r i) ∧ elem n r / elem (n-k) r = s x ^ (p-1) * d) :
    (∀ x, ‖x‖ = 1 → s x = roundRadius n k p d) ∧
      frontier (body s) = sphere 0 (roundRadius n k p d) := by
  let R := roundRadius n k p d
  let F := fun _ : Ambient n => d
  have hR : 0 < R := Real.rpow_pos_of_pos (mul_pos (choose_pos hk.le) hd) _
  have hF : Positive F := fun _ _ => hd
  have ha : Auxiliary k (exponent k p) s (rootDatum k F) s := by
    refine ⟨hs,hpos,fun x hx => ?_⟩
    obtain ⟨r,hr,hr',he'⟩ := he x hx
    exact ⟨_,hr,hr',(fixed_iff (Nat.ne_of_gt hk0) hk.le (hpos _ hx) (hF _ hx) p hr').mpr
      ((eq_1_1_iff_2_1 hk.le hr' (s x) d p).mpr he')⟩
  have hb := (prescribed_iff_auxiliary (Nat.ne_of_gt hk0) hk.le hF
    (s:=fun _ => R) (fun _ _ => rfl)).mp (round_prescribed hk.le hpk hd)
  have hc (x) (hx : ‖x‖ = 1) : R = R ^ exponent k p * rootDatum k F x / R := by
    obtain ⟨r,hr,_,h⟩ := hb.2.2 x hx
    rw [hr.unique (HasRadii.constant_function hx R _),speed_const hk.le (Nat.ne_of_gt hk0) hR] at h
    exact h
  obtain ⟨hq,hq'⟩ := exponent_bounds hk0 hp hpk
  have hu := (ha.normalize_fixed (Nat.ne_of_gt hk0) hk.le hR hc).unit_of_smooth
    (Nat.ne_of_gt hk0) hk hq hq' (fun x hx => contDiffAt_const.mul (hs3 _ hx))
  have hr (x) (hx : ‖x‖ = 1) : s x = R := by
    have hi := hu _ hx
    exact (mul_inv_cancel_left₀ hR.ne' (s x)).symm.trans (by rw [hi,mul_one])
  refine ⟨hr,?_⟩
  have hb' : body s = body (fun _ : Ambient n => R) := by
    ext z
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hr _ hx]
  rw [hb',body_constant n hR,frontier_closedBall _ hR.ne']

end PrescribedLp
