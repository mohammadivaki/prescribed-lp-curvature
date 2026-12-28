import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PrescribedLp.ChouWangBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The maximum argument in Lemma 2.2 of Hu and Ivaki

On a geodesic through a maximum of ζ we test ρ² against ζ(0) s^γ.
We keep an arbitrary principal frame. The first derivative identity is
(2.3) on each component on which the gradient does not vanish.
-/

open Filter Topology
noncomputable section
namespace PrescribedLp
namespace Gradient

/-- At the maximum of a quotient, the first two directional derivatives
can be compared without differentiating a quotient twice. -/
theorem maximum_test {a b a' b' : ℝ → ℝ} {a₂ b₂ γ : ℝ}
    (ha : 0 < a 0) (hm : IsLocalMax (fun t => b t / a t ^ γ) 0)
    (da : ∀ᶠ t in 𝓝 0, HasDerivAt a (a' t) t)
    (db : ∀ᶠ t in 𝓝 0, HasDerivAt b (b' t) t)
    (dda : HasDerivAt a' a₂ 0) (ddb : HasDerivAt b' b₂ 0) :
    a 0 * b' 0 = γ * b 0 * a' 0 ∧
    a 0 ^ 2 * b₂ ≤ γ * b 0 * ((γ - 1) * a' 0 ^ 2 + a 0 * a₂) := by
  let c := b 0 / a 0 ^ γ
  let u := fun t => b t - c * a t ^ γ
  let u' := fun t => b' t - c * (a' t * γ * a t ^ (γ - 1))
  have da0 := da.self_of_nhds
  have hap := da0.continuousAt.eventually (lt_mem_nhds ha)
  have hc : u 0 = 0 := by
    dsimp [u,c]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha γ).ne', sub_self]
  have hu : IsLocalMax u 0 := by
    filter_upwards [hm,hap] with t ht ht'
    rw [hc]
    exact sub_nonpos.mpr ((div_le_iff₀ (Real.rpow_pos_of_pos ht' γ)).mp ht)
  have du : ∀ᶠ t in 𝓝 0, HasDerivAt u (u' t) t := by
    filter_upwards [da,db,hap] with t at' bt' (ht : 0 < a t)
    exact bt'.sub ((at'.rpow_const (p := γ) (.inl ht.ne')).const_mul c)
  have ddu := ddb.sub (((dda.mul_const γ).mul
    (da0.rpow_const (p := γ - 1) (.inl ha.ne'))).const_mul c)
  have he : deriv u =ᶠ[𝓝 0] u' := du.mono fun _ h => h.deriv
  have df := hu.hasDerivAt_eq_zero du.self_of_nhds
  have ds := ChouWang.second_deriv_nonpos hu du.self_of_nhds.continuousAt
  have dd : HasDerivAt u' _ 0 := ddu
  rw [he.deriv_eq,dd.deriv] at ds
  have hγ := Real.rpow_pos_of_pos ha γ
  dsimp [u',c] at df
  dsimp [c] at ds
  rw [Real.rpow_sub_one ha.ne' γ] at df
  rw [Real.rpow_sub_one ha.ne' (γ - 1), Real.rpow_sub_one ha.ne' γ] at ds
  constructor
  · field_simp at df
    linarith
  · field_simp at ds
    linarith

/-- Component form of (2.3) and its consequence for the diagonal second
derivative. Here A is ρ², u is a component of ∇s, r a principal radius,
and t is the derivative of the corresponding diagonal entry in the
direction ∇s. -/
theorem principal_direction {s A γ u r t : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hγ' : γ ≤ 2)
    (hu : u ^ 2 ≤ A) (he : s * (2 * r * u) = γ * A * u)
    (hd : s ^ 2 * (2 * (t + r ^ 2 - s * r)) ≤
      γ * A * ((γ - 1) * u ^ 2 + s * (r - s))) :
    2 * s * t ≤ (2 * s ^ 2 + γ * A) * r := by
  have ha := (sq_nonneg u).trans hu
  have hh : γ * A * ((γ - 1) * u ^ 2) ≤ 2 * s ^ 2 * r ^ 2 := by
    by_cases hz : u = 0
    · simp [hz]
      positivity
    have hr : 2 * s * r = γ * A := by
      apply mul_right_cancel₀ hz
      linarith only [he]
    have hb : (γ - 1) * u ^ 2 ≤ γ / 2 * A :=
      (mul_le_mul_of_nonneg_right (by linarith : γ - 1 ≤ γ / 2) (sq_nonneg u)).trans
        (mul_le_mul_of_nonneg_left hu (by positivity))
    calc
      _ ≤ γ * A * (γ / 2 * A) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (γ * A) ^ 2 / 2 := by ring
      _ = _ := by rw [← hr]; ring
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh, hd, show 0 ≤ γ * A * s ^ 2 by positivity]

variable {n k : ℕ} {p γ M L s A G : ℝ}

/-- The weighted sum of the diagonal inequalities on page 6, after
division by F. Here wᵢ = Fⁱⁱ / F, G = |∇s|² and L = ⟨∇ log f, ∇s⟩. -/
theorem weighted_trace {w r t : Fin n → ℝ}
    (hs : 0 < s) (hA : A = s ^ 2 + G)
    (hw : ∀ i, 0 ≤ w i) (euler : ∑ i, w i * r i = k)
    (hpde : ∑ i, w i * t i = (p - 1) * G / s + L)
    (hd : ∀ i, 2 * s * t i ≤ (2 * s ^ 2 + γ * A) * r i) :
    (p - 1 - k * γ / 2) * G + s * L ≤ k * (1 + γ / 2) * s ^ 2 := by
  have hh : 2 * s * (∑ i, w i * t i) ≤ (2 * s ^ 2 + γ * A) * ∑ i, w i * r i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm, mul_left_comm (2 * s ^ 2 + γ * A)]
    exact mul_le_mul_of_nonneg_left (hd i) (hw i)
  rw [hpde, euler, hA, mul_add, mul_assoc 2 s, mul_div_cancel₀ _ hs.ne'] at hh
  linarith only [hh]

/-- An explicit choice of β in Lemma 2.2. The parameter M bounds |∇ log f|. -/
def beta (p : ℝ) (k : ℕ) (γ M : ℝ) : ℝ :=
  let a := p - 1 - k * γ / 2
  2 + (2 * a * (k * (1 + γ / 2)) + M ^ 2) / a ^ 2

theorem beta_ge_two (ha : 0 < p - 1 - k * γ / 2) (hγ : 0 < γ) :
    2 ≤ beta p k γ M := by
  unfold beta
  exact le_add_of_nonneg_right (by positivity)

private theorem young (a s G L M : ℝ) (hg : 0 ≤ G) (hL : L ^ 2 ≤ M ^ 2 * G) :
    -(a ^ 2 * G + M ^ 2 * s ^ 2) ≤ 2 * a * s * L := by
  rcases hg.eq_or_lt with rfl | hg
  · have hl : L = 0 := by nlinarith
    rw [hl]
    linarith only [show 0 ≤ M ^ 2 * s ^ 2 by positivity]
  apply le_of_mul_le_mul_right _ hg
  linarith only [sq_nonneg (a * G + s * L), mul_le_mul_of_nonneg_left hL (sq_nonneg s)]

/-- The last inequality on page 6. Young's inequality bounds the mixed
term using only the actual value of |∇s| at the maximum. -/
theorem estimate_at_maximum
    (hg : 0 ≤ G) (hA : A = s ^ 2 + G) (hL : L ^ 2 ≤ M ^ 2 * G)
    (ha : 0 < p - 1 - k * γ / 2)
    (ht : (p - 1 - k * γ / 2) * G + s * L ≤ k * (1 + γ / 2) * s ^ 2) :
    A ≤ beta p k γ M * s ^ 2 := by
  let a := p - 1 - k * γ / 2
  let b := k * (1 + γ / 2)
  change 0 < a at ha
  change a * G + s * L ≤ b * s ^ 2 at ht
  change A ≤ (2 + (2 * a * b + M ^ 2) / a ^ 2) * s ^ 2
  have hh : a ^ 2 * G ≤ (2 * a * b + M ^ 2) * s ^ 2 := by
    linarith only [young a s G L M hg hL, mul_le_mul_of_nonneg_left ht ha.le]
  field_simp
  rw [hA]
  linarith only [hh,show 0 ≤ a ^ 2 * s ^ 2 by positivity]

theorem power_estimate {R : ℝ} (hs : 0 < s) (hR : s ≤ R)
    (ha : 0 < p - 1 - k * γ / 2) (hγ : 0 < γ) (hγ' : γ ≤ 2)
    (hb : A ≤ beta p k γ M * s ^ 2) :
    A / s ^ γ ≤ beta p k γ M * R ^ (2 - γ) := by
  have h := Real.rpow_le_rpow hs.le hR (sub_nonneg.mpr hγ')
  have hp : (0 : ℝ) ≤ beta p k γ M := (by norm_num : (0 : ℝ) ≤ 2).trans (beta_ge_two ha hγ)
  refine (div_le_div_of_nonneg_right hb (Real.rpow_nonneg hs.le γ)).trans ?_
  rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub hs]
  exact mul_le_mul_of_nonneg_left h hp

end Gradient
end PrescribedLp

