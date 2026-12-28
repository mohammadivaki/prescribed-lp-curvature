import PrescribedLp.Gradient
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum

open Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ} {x v : E}

/-- The tangential gradient of the restriction of a one-homogeneous function. -/
def tangential (h : E → ℝ) (x : E) := gradient h x - h x • x

/-- The Euclidean Hessian of the homogeneous extension, as an endomorphism. -/
abbrev radii (h : E → ℝ) (x : E) := fderiv ℝ (gradient h) x

theorem grad_reg (hh : ContDiffAt ℝ 3 h x) : ContDiffAt ℝ 2 (gradient h) x := by
  let L : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  exact L.contDiff.contDiffAt.comp x (hh.fderiv_right (m := 2) (by norm_num))

theorem radial (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) : ⟪gradient h x,x⟫ = h x := by
  rw [inner_gradient_left]
  have hw : HasFDerivAt h (fderiv ℝ h x) ((1 : ℝ) • x) := by
    simpa using (hh.differentiableAt (by simp)).hasFDerivAt
  have hd := hw.comp_hasDerivAt (f := fun t : ℝ => t • x) 1
    ((hasDerivAt_id' (1 : ℝ)).smul_const x)
  have he : (fun t : ℝ => t * h x) =ᶠ[𝓝 1] h ∘ (fun t : ℝ => t • x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht using (ho t ht x).symm
  simpa using (hd.congr_of_eventuallyEq he).unique ((hasDerivAt_id' (1 : ℝ)).mul_const (h x))

theorem hessian_pair (hh : ContDiffAt ℝ 3 h x) (v w : E) :
    ⟪radii h x v, w⟫ = fderiv ℝ (fderiv ℝ h) x v w := by
  have he : (fun y => ⟪gradient h y,w⟫) = (fun y => fderiv ℝ h y w) :=
    funext fun _ => inner_gradient_left
  have h0 := congrArg (fun u : E → ℝ => fderiv ℝ u x v) he
  rw [fderiv_inner_apply ℝ ((grad_reg hh).differentiableAt (by simp)) (differentiableAt_const w),
    fderiv_clm_apply ((hh.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp))
      (differentiableAt_const w)] at h0
  simpa [radii] using h0

theorem hessian_symm (hh : ContDiffAt ℝ 3 h x) (v w : E) :
    ⟪radii h x v,w⟫ = ⟪radii h x w,v⟫ := by
  rw [hessian_pair hh, hessian_pair hh]
  exact (hh.isSymmSndFDerivAt (by norm_num)).eq v w

theorem radial_pair (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (v : E) : ⟪radii h x v,x⟫ = 0 := by
  have he : (fun y => ⟪gradient h y,y⟫) =ᶠ[𝓝 x] h :=
    (hh.eventually (by simp)).mono fun _ hy => radial ho hy
  have hg := congrArg (fun u : E →L[ℝ] ℝ => u v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_inner_apply ℝ ((grad_reg hh).differentiableAt (by simp)) (show DifferentiableAt ℝ (fun y : E => y) x from differentiableAt_id)] at hg
  simpa [radii, inner_gradient_left] using hg

theorem radial_zero (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) : radii h x x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [hessian_symm hh]
  exact radial_pair ho hh _

theorem dradii_reg (hh : ContDiffAt ℝ 3 h x) : DifferentiableAt ℝ (radii h) x :=
  ((grad_reg hh).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem third_symm (hh : ContDiffAt ℝ 3 h x) (v w z : E) :
    ⟪fderiv ℝ (radii h) x v w,z⟫ = ⟪fderiv ℝ (radii h) x z v,w⟫ := by
  have he : (fun y => ⟪radii h y w,z⟫) =ᶠ[𝓝 x] fun y => ⟪radii h y z,w⟫ :=
    (hh.eventually (by simp)).mono fun _ hy => hessian_symm hy w z
  have hd (a : E) : DifferentiableAt ℝ (fun y => radii h y a) x :=
    (dradii_reg hh).clm_apply (differentiableAt_const a)
  have he' := congrArg (fun u : E →L[ℝ] ℝ => u v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_inner_apply ℝ (hd w) (differentiableAt_const z),
    fderiv_inner_apply ℝ (hd z) (differentiableAt_const w),
    fderiv_clm_apply (dradii_reg hh) (differentiableAt_const w),
    fderiv_clm_apply (dradii_reg hh) (differentiableAt_const z)] at he'
  have hg : fderiv ℝ (radii h) x v z = fderiv ℝ (radii h) x z v :=
    ((grad_reg hh).isSymmSndFDerivAt (by simp)).eq v z
  simpa [hg] using he'

theorem third_radial (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (v : E) :
    ⟪fderiv ℝ (radii h) x v v,x⟫ = -⟪radii h x v,v⟫ := by
  have he : (fun y => ⟪radii h y v,y⟫) =ᶠ[𝓝 x] fun _ => 0 :=
    (hh.eventually (by simp)).mono fun _ hy => radial_pair ho hy v
  have hd : DifferentiableAt ℝ (fun y => radii h y v) x :=
    (dradii_reg hh).clm_apply (differentiableAt_const v)
  have he' := congrArg (fun u : E →L[ℝ] ℝ => u v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_inner_apply ℝ hd (show DifferentiableAt ℝ (fun y : E => y) x from differentiableAt_id),
    fderiv_clm_apply (dradii_reg hh) (differentiableAt_const v)] at he'
  simp at he'
  exact eq_neg_of_add_eq_zero_right he'

theorem tangent_orth (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (hx : ‖x‖ = 1) : ⟪x,tangential h x⟫ = 0 := by
  rw [real_inner_comm,tangential,inner_sub_left,radial ho hh,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hx]
  ring

theorem norm_gradient_sq (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (hx : ‖x‖ = 1) :
    ‖gradient h x‖ ^ 2 = h x ^ 2 + ‖tangential h x‖ ^ 2 := by
  rw [tangential,norm_sub_sq_real,real_inner_smul_right,radial ho hh,norm_smul,
    Real.norm_eq_abs,hx,mul_one,sq_abs]
  ring

theorem tangential_deriv (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (hx : ‖x‖ = 1) :
    fderiv ℝ h x (tangential h x) = ‖tangential h x‖ ^ 2 := by
  rw [← inner_gradient_left,← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; unfold tangential
  rw [inner_sub_left,real_inner_smul_left,tangent_orth ho hh hx,mul_zero,sub_zero]

open ChouWang

section
omit [FiniteDimensional ℝ E]

def velocity (x v : E) (t : ℝ) : E := -Real.sin t • x + Real.cos t • v

@[simp] theorem velocity_zero (x v : E) : velocity x v 0 = v := by simp [velocity]

theorem arc_deriv (x v : E) (t : ℝ) : HasDerivAt (arc x v) (velocity x v t) t :=
  ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const v)

theorem velocity_deriv (x v : E) : HasDerivAt (velocity x v) (-x) 0 := by
  exact (((Real.hasDerivAt_sin 0).neg.smul_const x).add
    ((Real.hasDerivAt_cos 0).smul_const v)).congr_deriv (by simp)

theorem along_arc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hd : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (f ∘ arc x v) (fderiv ℝ f x v) 0 := by
  have hh : DifferentiableAt ℝ f (arc x v 0) := by simpa
  simpa only [arc_zero, velocity_zero] using
    (hh.hasFDerivAt.comp_hasDerivAt 0 (arc_deriv x v 0))

end

def radiusDerivative (h : E → ℝ) (x v : E) : ℝ :=
  ⟪fderiv ℝ (radii h) x (tangential h x) v,v⟫

theorem third_identity (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (v : E) :
    ⟪gradient h x,fderiv ℝ (radii h) x v v⟫ =
      radiusDerivative h x v - h x * ⟪radii h x v,v⟫ := by
  rw [radiusDerivative, ← third_symm hh v v (tangential h x),
    tangential,inner_sub_right,real_inner_smul_right,third_radial ho hh,real_inner_comm]
  ring

/-- The diagonal second derivative test applied to (s² + |∇s|²)/s^γ.
An ambient support function has Euclidean gradient sx + ∇s on the sphere. -/
theorem directional_inequality {γ r : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 2)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 3 h x) (hx : ‖x‖ = 1) (hs : 0 < h x)
    (hv : ‖v‖ = 1) (horth : ⟪x,v⟫ = 0) (heig : radii h x v = r • v)
    (hmax : ∀ y, ‖y‖ = 1 → ‖gradient h y‖ ^ 2 / h y ^ γ ≤ ‖gradient h x‖ ^ 2 / h x ^ γ) :
    2 * h x * radiusDerivative h x v ≤ (2 * h x ^ 2 + γ * ‖gradient h x‖ ^ 2) * r := by
  let a := h ∘ arc x v
  let b := fun t => ‖gradient h (arc x v t)‖ ^ 2
  let a' := fun t => ⟪gradient h (arc x v t),velocity x v t⟫
  let b' := fun t => 2 * ⟪gradient h (arc x v t),radii h (arc x v t) (velocity x v t)⟫
  have hh' : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 3 h (arc x v t) := by
    have hc : ContinuousAt (arc x v) 0 := (arc_deriv x v 0).continuousAt
    apply hc.eventually
    simpa using hh.eventually (by simp)
  have da : ∀ᶠ t in 𝓝 0, HasDerivAt a (a' t) t := by
    filter_upwards [hh'] with t ht
    dsimp only [a,a']
    rw [inner_gradient_left]
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (arc_deriv x v t)
  have db : ∀ᶠ t in 𝓝 0, HasDerivAt b (b' t) t := by
    filter_upwards [hh'] with t ht
    exact (((grad_reg ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (arc_deriv x v t)).norm_sq
  have dG := along_arc ((grad_reg hh).differentiableAt (by simp)) v
  have dH := along_arc (dradii_reg hh) v
  have hvv : ⟪radii h x v,v⟫ = r := by
    rw [heig,real_inner_smul_left, real_inner_self_eq_norm_sq,hv]
    ring
  have dda : HasDerivAt a' (r - h x) 0 := by
    apply (dG.inner ℝ (velocity_deriv x v)).congr_deriv
    simp only [Function.comp_apply,arc_zero,inner_neg_right,velocity_zero]
    rw [radial ho hh, show ⟪fderiv ℝ (gradient h) x v,v⟫ = r from hvv]
    ring
  have ddb : HasDerivAt b' (2 * (radiusDerivative h x v + r ^ 2 - h x * r)) 0 := by
    apply ((dG.inner ℝ (dH.clm_apply (velocity_deriv x v))).const_mul 2).congr_deriv
    simp only [Function.comp_apply, arc_zero, velocity_zero, map_neg, radial_zero ho hh,
      neg_zero,add_zero]
    rw [third_identity ho hh, hvv, real_inner_self_eq_norm_sq]
    change 2 * (_ + ‖radii h x v‖ ^ 2) = _
    rw [heig,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have hm : IsLocalMax (fun t => b t / a t ^ γ) 0 :=
    arc_max (h := fun y => ‖gradient h y‖ ^ 2 / h y ^ γ) hx hv horth hmax
  obtain ⟨de,dd⟩ := maximum_test (show 0 < a 0 by simpa [a]) hm da db dda ddb
  simp only [a,a',b,b',Function.comp_apply,arc_zero,velocity_zero,heig,
    real_inner_smul_right] at de dd
  have ht := real_inner_mul_inner_self_le (gradient h x) v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,← sq] at ht
  exact principal_direction hs hγ hγ' ht (by linarith only [de]) dd

