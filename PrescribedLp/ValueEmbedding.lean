import PrescribedLp.LinearEstimate
import PrescribedLp.EKApplications

/-! # The value component of a two-jet is Lipschitz -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {s : Ambient n → ℝ} {M : ℝ}

theorem lip_sphere (hM : 0 ≤ M) (hv : ∀ x, ‖x‖ = 1 → |s x| ≤ M)
    (hd : ∀ x ∈ outer n, DifferentiableAt ℝ s x ∧ ‖fderiv ℝ s x‖ ≤ 4*M) :
    ∃ a : H n 1 ℝ, (∀ p : RoundSphere n, a p = s p) ∧ ‖a‖ ≤ 9*M := by
  have hh (p q : RoundSphere n) : dist (s p) (s q) ≤ 8*M * dist p q := by
    rcases le_total (dist p q) (1/4) with he|he
    · have h := (convex_ball (q:Ambient n) (2 * (1/4))).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hd z (ball_outer q hz)).1) (fun z hz => (hd z (ball_outer q hz)).2)
        (mem_ball_self (by norm_num)) (lt_of_le_of_lt he (by norm_num : (1:ℝ)/4 < 2*(1/4)))
      rw [← dist_eq_norm,← dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    · rw [Real.dist_eq]
      apply (abs_sub _ _).trans
      nlinarith [hv _ (norm_sphere_point p),hv _ (norm_sphere_point q)]
  have he : HolderOnWith ⟨8*M,by positivity⟩ 1 s (sphere 0 1) := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [NNReal.coe_one,Real.rpow_one]
    exact hh ⟨x,hx⟩ ⟨y,hy⟩
  let a : H n 1 ℝ := HolderSpace.ofHolderOnWith zero_lt_one isBounded_sphere he
  refine ⟨a,fun _ => rfl,?_⟩
  have h₀ (p : RoundSphere n) : ‖a p‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hv _ (norm_sphere_point p)
  apply (HolderSpace.norm_le_of_norm_le_of_norm_sub_le hM
    (by positivity : 0 ≤ 8*M) h₀ ?_).trans_eq (by ring)
  intro x y
  rw [← dist_eq_norm,NNReal.coe_one,Real.rpow_one]
  exact hh x y

theorem value_lip (u : C2 n α) :
    ∃ a : H n 1 ℝ, (∀ p : RoundSphere n, a p = lift u p) ∧ ‖a‖ ≤ 9 * ‖u‖ :=
  lip_sphere (norm_nonneg u) (fun x hx => val_bound u ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩)
    (fun _ hx => ⟨(lift_reg u (outer_ne hx)).differentiableAt two_ne_zero,first_near u hx⟩)

theorem bound_lip (hM : 0 ≤ M) (h : EK.Bounds s M) :
    ∃ a : H n 1 ℝ, (∀ p : RoundSphere n, a p = s p) ∧ ‖a‖ ≤ 9*M := by
  obtain ⟨a,he,ha⟩ := lip_sphere (s:=extend s) hM
    (fun x hx => by rw [extend_eq _ hx]; exact h.val x hx)
    (fun x hx => ⟨(h.smooth.extend_at (outer_ne hx)).differentiableAt two_ne_zero,
      (h.grad_le (outer_ne hx)).trans (by linarith)⟩)
  exact ⟨a,fun p => (he p).trans (extend_eq _ (norm_sphere_point p)),ha⟩

def valueOne (n : ℕ) (α : ℝ≥0) : C2 n α →L[ℝ] H n 1 ℝ :=
  let L : C2 n α →ₗ[ℝ] H n 1 ℝ :=
    { toFun := fun u => (value_lip u).choose
      map_add' := by
        intro u v
        ext p
        rw [(value_lip (u+v)).choose_spec.1,HolderSpace.add_apply,
          (value_lip u).choose_spec.1,(value_lip v).choose_spec.1,map_add,Pi.add_apply]
      map_smul' := by
        intro t u
        ext p
        rw [(value_lip (t • u)).choose_spec.1,HolderSpace.smul_apply,
          (value_lip u).choose_spec.1,map_smul,Pi.smul_apply]
        rfl }
  L.mkContinuous 9 (fun u => (value_lip u).choose_spec.2)

def upgrade (hβ : β ≤ 1) : C2 n α →L[ℝ] H n β ℝ :=
  HolderSpace.inclusionL hβ ∘L valueOne n α

@[simp] theorem upgrade_apply (hβ : β ≤ 1) (u : C2 n α) (p : RoundSphere n) :
    upgrade hβ u p = lift u p := by
  rw [upgrade,ContinuousLinearMap.comp_apply,HolderSpace.inclusionL_apply]
  exact (value_lip u).choose_spec.1 p

end PrescribedLp.Spherical
