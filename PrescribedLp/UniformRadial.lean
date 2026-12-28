import PrescribedLp.UniformCalculus
import PrescribedLp.JetConstructor

/-! # The C^r norm on the sphere and derivatives on a fixed annulus -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}

def Scales (r : ℕ) (u : E → Y) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ x, x ≠ 0 → u (a • x) = (a⁻¹ ^ r) • u x

variable {u : E → Y} {a : ℝ} {r : ℕ}

theorem Scales.deriv (h : Scales r u) (hd : ∀ y, y ≠ 0 → DifferentiableAt ℝ u y) :
    Scales (r+1) (fderiv ℝ u) := by
  intro a ha y hy
  have he : u ∘ (fun z => a • z) =ᶠ[𝓝 y] a⁻¹ ^ r • u :=
    (eventually_ne_nhds hy).mono fun _ hz => h a ha _ hz
  have h₁ := (hd _ (smul_ne_zero ha.ne' hy)).hasFDerivAt.comp (f:=fun z => a • z) y
    ((hasFDerivAt_id y).const_smul a)
  have hh := h₁.unique (((hd _ hy).hasFDerivAt.const_smul (a⁻¹ ^ r)).congr_of_eventuallyEq he)
  ext z
  have h' := DFunLike.congr_fun hh z
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul] at h'
  rw [smul_apply,pow_succ',mul_smul,← h',inv_smul_smul₀ ha.ne']

theorem Scales.norm (h : Scales r u) (hd : ∀ y, y ≠ 0 → ContDiffAt ℝ m u y)
    (hx : x ≠ 0) (ha : 0 < a) :
    ‖iteratedFDeriv ℝ m u (a • x)‖ = (a⁻¹ ^ (m+r)) * ‖iteratedFDeriv ℝ m u x‖ := by
  induction m generalizing Y r with
  | zero =>
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero,h _ ha _ hx,norm_smul,
      Real.norm_of_nonneg (by positivity),zero_add]
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,show m+1+r = m+(r+1) by omega]
    exact ih (h.deriv (fun _ hy => (hd _ hy).differentiableAt (by simp)))
      (fun _ hy => (hd _ hy).fderiv_right (by simp))

/-- The order-r norm is measured by the derivatives of the extension
homogeneous of degree zero on the unit sphere. -/
structure SphereBound (r : ℕ) (f : Ambient n → ℝ) (M : ℝ) : Prop where
  scale : Scales 0 f
  smooth : ∀ y, y ≠ 0 → ContDiffAt ℝ r f y
  bound : ∀ i ≤ r, ∀ x, ‖x‖ = 1 → ‖iteratedFDeriv ℝ i f x‖ ≤ M

variable {f : Ambient n → ℝ}

theorem SphereBound.lower (h : SphereBound r f M) (hm : m ≤ r) : SphereBound m f M :=
  ⟨h.scale,fun y hy => (h.smooth y hy).of_le (by exact_mod_cast hm),
    fun _ hi => h.bound _ (hi.trans hm)⟩

theorem SphereBound.near {x : Ambient n} (hx : ‖x‖ = 1)
    (h : ∀ j, SphereBound r (S j) M) : NearBounds r S x (2^r*M) := by
  have ht : ∀ᶠ y in 𝓝 x, 1/2 < ‖y‖ := continuousAt_id.norm.eventually
    (lt_mem_nhds (by simpa [hx] using (show (1:ℝ)/2 < 1 by norm_num)))
  filter_upwards [ht] with y hy j
  have hp : 0 < ‖y‖ := by linarith
  have hn := norm_pos_iff.mp hp
  refine ⟨(h j).smooth _ hn,fun i hi => ?_⟩
  have he := (h j).scale.norm ((h j).lower hi).smooth (point_ne (point y hn)) hp
  rw [point_mul,add_zero] at he
  rw [he]
  have hi' : ‖y‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hi' i).trans
    (pow_le_pow_right₀ (by norm_num) hi)) ((h j).bound i hi _ (norm_sphere_point _))
    (norm_nonneg _) (by positivity)

end PrescribedLp.Uniform
