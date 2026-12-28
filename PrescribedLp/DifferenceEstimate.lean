import TauCeti.Analysis.Holder.Normed

/-! # A difference estimate with a loss of Hölder exponent -/

open Filter Metric Topology Set TauCeti
open scoped NNReal
noncomputable section

namespace PrescribedLp.Spherical

variable {X Y : Type} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
  {a b : HolderSpace α X Y} {K d β : ℝ}

omit [NormedSpace ℝ Y] in
private theorem sub_four (x y z w : Y) :
    ‖(x-y)-(z-w)‖ ≤ dist x z + dist y w := by
  rw [show (x-y)-(z-w) = (x-z)-(y-w) by abel,dist_eq_norm,dist_eq_norm]
  exact norm_sub_le _ _

theorem difference_bound (h : (α:ℝ) ≤ β) (hK : 0 ≤ K) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hab : ∀ p : X, dist (a p) (b p) ≤ K * d ^ β)
    (ha : ∀ p q : X, dist (a p) (a q) ≤ K * dist p q ^ β)
    (hb : ∀ p q : X, dist (b p) (b q) ≤ K * dist p q ^ β) :
    dist a b ≤ (3*K) * d ^ (β - α) := by
  have hn := sub_nonneg.mpr h
  have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ β = x ^ (β - α) * x ^ (α:ℝ) := by
    rw [← Real.rpow_add_of_nonneg hx hn (show (0:ℝ) ≤ (α:ℝ) from α.2),sub_add_cancel]
  let M := K * d ^ (β - α)
  have hp : 0 ≤ M := mul_nonneg hK (Real.rpow_nonneg hd _)
  have h₀ (p : X) : ‖(a-b) p‖ ≤ M := by
    rw [HolderSpace.sub_apply,← dist_eq_norm]
    apply (hab p).trans
    rw [hpow d hd,← mul_assoc]
    exact mul_le_of_le_one_right hp (Real.rpow_le_one hd hd' α.2)
  have h₁ (p q : X) : ‖(a-b) p - (a-b) q‖ ≤ 2*M * dist p q ^ (α:ℝ) := by
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply]
    rcases le_total (dist p q) d with hl | hl
    · apply (sub_four _ _ _ _).trans
      apply (add_le_add (ha p q) (hb p q)).trans
      rw [hpow _ dist_nonneg,← two_mul,← mul_assoc K,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hl hn) hK) (by norm_num))
        (Real.rpow_nonneg dist_nonneg _)
    · apply (norm_sub_le _ _).trans
      rw [← dist_eq_norm,← dist_eq_norm]
      apply (add_le_add (hab p) (hab q)).trans
      rw [hpow _ hd,← two_mul,← mul_assoc K,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hl α.2) (by positivity)
  rw [dist_eq_norm]
  exact (HolderSpace.norm_le_of_norm_le_of_norm_sub_le hp (by positivity) h₀ h₁).trans_eq
    (by unfold M; ring)

end PrescribedLp.Spherical
