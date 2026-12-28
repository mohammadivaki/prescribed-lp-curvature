import PrescribedLp.UniformHolder
import PrescribedLp.DifferenceEstimate
import PrescribedLp.Residual

/-! # Restriction to a linearly moved sphere -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


def pull (hα : α ≤ 1) (f : Ambient n → Y) (R : Endom n) : H n α Y :=
  compose f (HolderSpace.compLeftL R (normal n hα))

theorem pull_apply (hα : α ≤ 1) (hαβ : α ≤ β) (hβ : 0 < β) {C : ℝ≥0}
    {R : Endom n} (hf : HolderOnWith C β (fun x => f (R x)) (sphere 0 1)) (p : RoundSphere n) :
    pull hα f R p = f (R p) := by
  let g : H n β Y := HolderSpace.ofHolderOnWith hβ isBounded_sphere hf
  unfold pull
  rw [compose_of_eq _ _ (HolderSpace.inclusionL hαβ g) (fun y => by
    rw [HolderSpace.compLeftL_apply,normal_apply]; rfl)]
  rfl

theorem dist_apply_normal (R S : Endom n) (p : RoundSphere n) :
    dist (R p) (S p) ≤ dist R S := by
  rw [dist_eq_norm,dist_eq_norm,← sub_apply]
  simpa only [norm_sphere_point,mul_one] using (R-S).le_opNorm p.val

theorem pull_estimates (hα : α ≤ 1) (hαβ : α ≤ β) (hβ : 0 < β)
    (hf : ∀ x, ‖x‖ = 1 → HolderRegularAt 0 β f x) :
    ∃ (C : ℝ) (U : Set (Endom n)), 0 ≤ C ∧ U ∈ 𝓝 1 ∧
      (∀ R ∈ U, ∀ p : RoundSphere n, pull hα f R p = f (R p)) ∧
      ∀ R ∈ U, ∀ S ∈ U, dist (pull hα f R) (pull hα f S) ≤ C * dist R S ^ ((β:ℝ) - α) := by
  obtain ⟨K,V,hV,hK⟩ := near_identity_holder hf
  let U := V ∩ ball (1:Endom n) (1/2)
  have hU : U ∈ 𝓝 (1:Endom n) := inter_mem hV (ball_mem_nhds _ (by norm_num))
  let C := (K:ℝ) * (2:ℝ) ^ (β:ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hle : (K:ℝ) ≤ C := le_mul_of_one_le_right K.2
    (Real.one_le_rpow (by norm_num) β.2)
  have ha (R : Endom n) (hR : R ∈ U) (p q : RoundSphere n) :
      dist (f (R p)) (f (R q)) ≤ C * dist p q ^ (β:ℝ) := by
    have hr : ‖R‖ ≤ 2 := by
      have hh := Metric.mem_ball.mp hR.2
      have hi : ‖(1:Endom n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith [(le_abs_self _).trans (abs_norm_sub_norm_le R (1:Endom n)),
        dist_eq_norm R (1:Endom n)]
    have hd : dist (R p) (R q) ≤ 2 * dist p q := by
      rw [dist_eq_norm, ← map_sub]
      exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    apply (hK R hR.1 R hR.1 p q).trans
    unfold C
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd β.2) K.2
  have he (R : Endom n) (hR : R ∈ U) (p : RoundSphere n) :
      pull hα f R p = f (R p) := by
    refine pull_apply hα hαβ hβ (C:=⟨C,hC⟩) (HolderOnWith.of_dist_le ?_) p
    intro x hx y hy
    exact ha R hR ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨3*C,U,by positivity,hU,he,?_⟩
  intro R hR S hS
  have hd : dist R S ≤ 1 := by
    linarith [Metric.mem_ball.mp hR.2,Metric.mem_ball.mp hS.2,dist_triangle_right R S 1]
  apply difference_bound (NNReal.coe_le_coe.mpr hαβ) hC dist_nonneg hd
  · intro p
    rw [he R hR,he S hS]
    exact (hK R hR.1 S hS.1 p p).trans (mul_le_mul hle
      (Real.rpow_le_rpow dist_nonneg (dist_apply_normal R S p) β.2)
      (Real.rpow_nonneg dist_nonneg _) hC)
  · intro p q
    rw [he R hR,he R hR]
    exact ha R hR p q
  · intro p q
    rw [he S hS,he S hS]
    exact ha S hS p q


theorem pull_near (hα : α ≤ 1) (hαβ : α < β)
    (hf : ∀ x, ‖x‖ = 1 → HolderRegularAt 0 β f x) :
    ∀ᶠ R in 𝓝 (1:Endom n), ∀ p : RoundSphere n, pull hα f R p = f (R p) := by
  obtain ⟨_,U,_,hU,h,_⟩ := pull_estimates hα hαβ.le (lt_of_le_of_lt (by simp) hαβ) hf
  exact mem_of_superset hU h

theorem pull_holder_zero (hα : α ≤ 1) (hαβ : α < β)
    (hf : ∀ x, ‖x‖ = 1 → HolderRegularAt 0 β f x) :
    HolderRegularAt 0 ((β:ℝ) - α) (pull hα f) 1 := by
  obtain ⟨C,U,hC,hU,_,hh⟩ := pull_estimates hα hαβ.le (lt_of_le_of_lt (by simp) hαβ) hf
  have he : HolderOnWith ⟨C,hC⟩ (β-α) (pull hα f) U := by
    refine HolderOnWith.of_dist_le fun R hR S hS => ?_
    rw [NNReal.coe_sub hαβ.le]
    exact hh R hR S hS
  refine ⟨contDiffAt_zero.mpr ⟨U,hU,he.continuousOn (tsub_pos_of_lt hαβ)⟩,C,hC,U,hU,?_⟩
  intro R hR S hS
  rw [dist_zero_jet]
  exact hh R hR S hS

end PrescribedLp.Spherical
