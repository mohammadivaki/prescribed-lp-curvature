import PrescribedLp.LinearSchauder
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-! # The global linear estimate -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Spherical

variable {α β : ℝ≥0} {n : ℕ} {T : Lin n α} {x : Ambient n}

theorem first_near (u : C2 n α) (hx : x ∈ outer n) : ‖fderiv ℝ (lift u) x‖ ≤ 4 * ‖u‖ := by
  rw [first u (outer_ne hx),radial_eq _ _ (outer_ne hx),pow_one,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul ((inv_norm_le hx).trans (by norm_num)) (grad_bound u _)
    (norm_nonneg _) (by norm_num)

theorem second_near (u : C2 n α) (hx : x ∈ outer n) :
    ‖fderiv ℝ (fderiv ℝ (lift u)) x‖ ≤ 4 * ‖u‖ := by
  rw [second u (outer_ne hx),radial_eq _ _ (outer_ne hx),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (inv_norm_le hx) 2).trans (by norm_num))
    (hess_bound u _) (norm_nonneg _) (by norm_num)

theorem value_gradient_lipschitz (u : C2 n α) (p q : RoundSphere n) (hpq : dist p q ≤ 1/4) :
    dist (value u p,gradient u p) (value u q,gradient u q) ≤ 4 * ‖u‖ * dist p q := by
  let f (z) := (lift u z,fderiv ℝ (lift u) z)
  have he (r : RoundSphere n) : (value u r,gradient u r) = f r := by
    simp [f,first_coe]
  rw [he,he,dist_eq_norm]
  change ‖f p - f q‖ ≤ 4 * ‖u‖ * dist (p:Ambient n) (q:Ambient n)
  rw [dist_eq_norm]
  have h₁ (z) (hz : z ∈ outer n) := (lift_reg u (outer_ne hz)).differentiableAt two_ne_zero
  have h₂ (z) (hz : z ∈ outer n) :=
    ((lift_reg u (outer_ne hz)).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero
  refine (convex_ball (q:Ambient n) (2 * (1/4))).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h₁ z (ball_outer q hz)).prodMk (h₂ z (ball_outer q hz))) ?_
    (mem_ball_self (by norm_num)) (lt_of_le_of_lt hpq (by norm_num : (1:ℝ)/4 < 2*(1/4)))
  intro z hz
  have ho := ball_outer q hz
  rw [(h₁ z ho).fderiv_prodMk (h₂ z ho),ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le (first_near u ho) (second_near u ho)

theorem jet_norm (h : β ≤ α) (u : C2 n α) (p : RoundSphere n) :
    ‖u.val p‖ ≤ ‖inclusion h u‖ := by
  rw [← inclusion_at h]
  exact (inclusion h u).val.norm_apply_le _

theorem jet_distance (h : β ≤ α) (u : C2 n α) (p q : RoundSphere n)
    (hpq : dist p q ≤ 1/4) :
    dist (u.val p) (u.val q) ≤ max (4*‖inclusion h u‖ * dist p q)
      (dist (hessian u p) (hessian u q)) := by
  have he (w : C2 n α) (r : RoundSphere n) :
      w.val r = (value w r,gradient w r,hessian w r) := by
    rw [jet_at,lift_coe,first_coe,second_coe]
  have hi := value_gradient_lipschitz (inclusion h u) p q hpq
  have hv (r : RoundSphere n) : value (inclusion h u) r = value u r := by simp [value]
  have hg (r : RoundSphere n) : gradient (inclusion h u) r = gradient u r := by simp [gradient]
  rw [Prod.dist_eq,hv,hv,hg,hg] at hi
  rw [he,he,Prod.dist_eq]
  refine max_le ((le_max_left _ _).trans (hi.trans (le_max_left _ _))) ?_
  rw [Prod.dist_eq]
  exact max_le ((le_max_right _ _).trans (hi.trans (le_max_left _ _))) (le_max_right _ _)

theorem Elliptic.compact_bound (h : Elliptic T) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, ∀ u, ‖u‖ ≤ C * (‖T u‖ + ‖inclusion hα.le u‖) := by
  obtain ⟨a,c,ht⟩ := h
  obtain ⟨C,hC,hS⟩ := ht.schauder hα hα'
  refine ⟨1 + max 8 C,fun u => ?_⟩
  let m := ‖inclusion hα.le u‖
  let b := ‖T u‖ + m
  have hm : 0 ≤ m := norm_nonneg _
  have hb : m ≤ b := le_add_of_nonneg_left (norm_nonneg _)
  have hb' : 0 ≤ b := hm.trans hb
  have h8 : 8*b ≤ max 8 C * b := mul_le_mul_of_nonneg_right (le_max_left _ _) hb'
  have hv (p) : |value u p| ≤ m := by
    have hh := val_bound (inclusion hα.le u) p
    rwa [inclusion_lift,lift_coe] at hh
  have hJ (p : RoundSphere n) := jet_norm hα.le u p
  change ‖u.val‖ ≤ (1 + max 8 C) * b
  rw [add_mul,one_mul]
  apply HolderSpace.norm_le_of_norm_le_of_norm_sub_le hb' (by positivity)
    (fun p => (hJ p).trans hb)
  intro p q
  rw [← dist_eq_norm]
  by_cases hp : dist p q ≤ 1/4
  · apply (jet_distance hα.le u p q hp).trans
    apply max_le
    · exact mul_le_mul (le_trans (by linarith only [hm,hb] : 4*m ≤ 8*b) h8)
        (rpow_small hα'.le dist_nonneg (hp.trans (by norm_num))) dist_nonneg (by positivity)
    · apply (hS u m hm hv p q hp).trans
      rw [add_comm m]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hb') (by positivity)
  have hs : (1:ℝ)/4 ≤ dist p q ^ (α:ℝ) :=
    (rpow_small hα'.le (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (by norm_num) (le_of_not_ge hp) α.coe_nonneg)
  rw [dist_eq_norm]
  exact ((norm_sub_le _ _).trans (add_le_add (hJ p) (hJ q))).trans
    (le_trans (by linarith only [hb] : m+m ≤ 8*b*(1/4))
      (mul_le_mul h8 hs (by norm_num) (by positivity)))

theorem Elliptic.bound (h : Elliptic T) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖u‖ ≤ C * ‖T u‖ := by
  obtain ⟨_,hb⟩ := h.compact_bound hα hα'
  obtain ⟨_,K,hK,hest⟩ := ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm
    (inclusion_compact hα) hb
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr h.injective
  obtain ⟨c,hc,he⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hest
    (M:=⊤) isClosed_univ (by rw [hker]; exact disjoint_bot_left)
  exact ⟨c⁻¹,inv_pos.mpr hc,fun u => (le_inv_mul_iff₀ hc).mpr (he u (by simp))⟩

end PrescribedLp.Spherical
