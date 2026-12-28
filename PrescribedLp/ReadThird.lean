import PrescribedLp.FourJets
import PrescribedLp.CompactSamples

/-! # The norm of the third differential of evaluation -/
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
variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ} {γ : ℝ≥0}
  {z : Z} {τ : Z →L[ℝ] ℝ} {b : Z →L[ℝ] Even n α}

variable {a : Z →ₗ[ℝ] UniformField n (Third n)}
         {c : Z →ₗ[ℝ] UniformField n (Fourth n)}

structure Fields (b : Z →L[ℝ] Even n α) (a : Z →ₗ[ℝ] UniformField n (Third n))
    (c : Z →ₗ[ℝ] UniformField n (Fourth n)) : Prop where
  third : ∀ u p, ‖a u p‖ ≤ ‖u‖
  fourth : ∀ u p, ‖c u p‖ ≤ ‖u‖
  diff : ∀ u x, x ≠ 0 →
    HasFDerivAt (radial 2 (hessian (b u).val)) (field 3 (a u) x) x ∧
    HasFDerivAt (field 3 (a u)) (field 4 (c u) x) x

namespace Fields
variable (h : Fields b a c)

def thirdEval (x : Ambient n) : Z →L[ℝ] Third n :=
  ((fieldAt 3 x).comp a).mkContinuous (‖x‖⁻¹ ^ 3) (fun u => by
    change ‖field 3 (a u) x‖ ≤ _
    by_cases hx : x = 0
    · subst x
      change ‖fieldAt 3 0 (a u)‖ ≤ _
      simp [fieldAt]
    rw [field_eq _ _ hx,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.third _ _) (by positivity))

theorem second_derivative (hx : x ≠ 0) (w : Z) :
    HasFDerivAt (fun y => sample2 ((even n α).subtypeL ∘L b) y w) (h.thirdEval x w) x := by
  refine (h.diff w x hx).1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [sample2_eq _ hy,second _ hy]
  rfl

theorem third_holder (hx : ‖x‖ = 1) : HolderRegularAt 0 1 h.thirdEval x := by
  have hu : outer n ∈ 𝓝 x := mem_of_superset
    (Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 2*(1/4)))
      (ball_outer (⟨x,mem_sphere_zero_iff_norm.mpr hx⟩ : RoundSphere n))
  apply op_lipschitz (M:=2^4) (by positivity)
  filter_upwards [hu] with y hy w
  have hd : HasFDerivAt (fun z => h.thirdEval z w) (field 4 (c w) y) y :=
    (h.diff w _ (outer_ne hy)).2
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv,field_eq _ _ (outer_ne hy),norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_norm_le hy) 4)
    (h.fourth w _) (norm_nonneg _) (by positivity)

include h
theorem second_class : ClassOn 1 1 (sample2 ((even n α).subtypeL ∘L b)) := by
  intro x hx
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  exact op_succ zero_lt_one le_rfl ((eventually_ne_nhds hn).mono
    fun _ hy => h.second_derivative hy) (h.third_holder hx)

theorem read_class : ClassOn 3 1 (reading b) := by
  intro x hx
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  have he := eventually_ne_nhds hn
  let L := (even n α).subtypeL ∘L b
  exact op_succ zero_lt_one le_rfl (he.mono fun _ hy => sample0_deriv L hy)
    (op_succ zero_lt_one le_rfl (he.mono fun _ hy => sample1_deriv L hy) (h.second_class x hx))

end Fields

end PrescribedLp.Spherical
