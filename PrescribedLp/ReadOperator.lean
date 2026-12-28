import PrescribedLp.OperatorEvaluation
import PrescribedLp.RadialHolder
import PrescribedLp.Orbit

/-! # Evaluation on the space of spherical two-jets -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Evaluation of a homogeneous tensor field off the origin. -/
def radEval (j : ℕ) (x : Ambient n) : H n α Y →L[ℝ] Y :=
  if hx : x = 0 then 0 else
    (‖x‖⁻¹ ^ j : ℝ) • HolderSpace.evalCLM (point x hx)

theorem radEval_apply (j : ℕ) (hx : x ≠ 0) (v : H n α Y) :
    radEval j x v = radial j v x := by
  rw [radEval,dite_eq_right hx,radial_eq _ _ hx]
  rfl

variable (b : Z →L[ℝ] C2 n α)

def sample0 (x : Ambient n) : Z →L[ℝ] ℝ := radEval 0 x ∘L value ∘L b
def sample1 (x : Ambient n) : Z →L[ℝ] Form n := radEval 1 x ∘L gradient ∘L b
def sample2 (x : Ambient n) : Z →L[ℝ] Hess n := radEval 2 x ∘L hessian ∘L b

theorem sample0_eq (hx : x ≠ 0) (w : Z) : sample0 b x w = lift (b w) x :=
  radEval_apply _ hx _

theorem sample1_eq (hx : x ≠ 0) (w : Z) : sample1 b x w = fderiv ℝ (lift (b w)) x := by
  rw [first _ hx]
  exact radEval_apply _ hx _

theorem sample2_eq (hx : x ≠ 0) (w : Z) :
    sample2 b x w = fderiv ℝ (fderiv ℝ (lift (b w))) x := by
  rw [second _ hx]
  exact radEval_apply _ hx _

theorem sample0_deriv (hx : x ≠ 0) (w : Z) :
    HasFDerivAt (fun y => sample0 b y w) (sample1 b x w) x := by
  rw [sample1_eq b hx]
  exact ((lift_reg (b w) hx).differentiableAt two_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => sample0_eq b hy w)

theorem sample1_deriv (hx : x ≠ 0) (w : Z) :
    HasFDerivAt (fun y => sample1 b y w) (sample2 b x w) x := by
  rw [sample2_eq b hx]
  exact (((lift_reg (b w) hx).fderiv_right (m:=1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
      ((eventually_ne_nhds hx).mono fun _ hy => sample1_eq b hy w)

theorem sample2_holder (hα0 : 0 < α) (hα : α ≤ 1) (hx : ‖x‖ = 1) :
    HolderRegularAt 0 α (sample2 b) x := by
  let L := hessian ∘L b
  let K := 32 * ‖L‖
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : outer n ∈ 𝓝 x := mem_of_superset
    (Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 2*(1/4)))
      (ball_outer (⟨x,mem_sphere_zero_iff_norm.mpr hx⟩ : RoundSphere n))
  have ho : HolderOnWith ⟨K,hK⟩ α (sample2 b) (outer n) := by
    refine HolderOnWith.of_dist_le fun y hy z hz => ?_
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (Real.rpow_nonneg dist_nonneg _))
      fun w => ?_
    change ‖radEval 2 y (L w) - radEval 2 z (L w)‖ ≤ K * dist y z ^ (α:ℝ) * ‖w‖
    rw [radEval_apply _ (outer_ne hy),radEval_apply _ (outer_ne hz),← dist_eq_norm]
    have hh := (rhs_holder hα (L w) (Subset.refl (outer n))).dist_le hy hz
    push_cast at hh
    apply hh.trans
    unfold K
    calc
      _ ≤ 32 * (‖L‖ * ‖w‖) * dist y z ^ (α:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L.le_opNorm w)
          (by norm_num)) (by positivity)
      _ = _ := by ring
  refine ⟨contDiffAt_zero.mpr ⟨_,hu,ho.continuousOn hα0⟩,K,hK,_,hu,fun y hy z hz => ?_⟩
  rw [dist_zero_jet]
  exact ho.dist_le hy hz

theorem sample0_class (hα : 0 < α) (hα' : α ≤ 1) : ClassOn 2 α (sample0 b) := by
  intro x hx
  have hx' : x ≠ 0 := by intro h; simp [h] at hx
  have ha := NNReal.coe_pos.mpr hα
  have ha' := NNReal.coe_le_coe.mpr hα'
  refine op_succ ha ha' ((eventually_ne_nhds hx').mono fun _ hy => sample0_deriv b hy) ?_
  exact op_succ ha ha' ((eventually_ne_nhds hx').mono fun _ hy => sample1_deriv b hy)
    (sample2_holder b hα hα' hx)

end PrescribedLp.Spherical
