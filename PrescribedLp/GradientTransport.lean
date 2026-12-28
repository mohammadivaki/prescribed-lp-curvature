import PrescribedLp.GradientMatrix
import Mathlib.Tactic.LinearCombination

/-! # The differentiated equation in a moving orthonormal frame -/

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient
open ChouWang

variable {n k : ℕ} {x u : Ambient n} {s f : Ambient n → ℝ} {p : ℝ}

def transport (x u v : Ambient n) (t : ℝ) :=
  v + ⟪u,v⟫ • (velocity x u t - u)

@[simp] theorem transport_zero (x u v : Ambient n) : transport x u v 0 = v := by
  simp [transport]

theorem transport_deriv (x u v : Ambient n) :
    HasDerivAt (transport x u v) (⟪u,v⟫ • (-x)) 0 := by
  simpa only [zero_add,sub_zero] using!
    (hasDerivAt_const (0 : ℝ) v).add
      (((velocity_deriv x u).sub (hasDerivAt_const 0 u)).const_smul ⟪u,v⟫)

theorem transport_tangent (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0)
    {v : Ambient n} (hv : ⟪x,v⟫ = 0) (t : ℝ) :
    ⟪arc x u t,transport x u v t⟫ = 0 := by
  have hux : ⟪u,x⟫ = 0 := (real_inner_comm x u).trans hxu
  simp only [transport,velocity,arc,inner_add_right,inner_add_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,hxu,hux,real_inner_self_eq_norm_sq,
    hx,hu,hv]
  ring

theorem transport_inner (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0)
    {v w : Ambient n} (hv : ⟪x,v⟫ = 0) (hw : ⟪x,w⟫ = 0) (t : ℝ) :
    ⟪transport x u v t,transport x u w t⟫ = ⟪v,w⟫ := by
  have hux : ⟪u,x⟫ = 0 := (real_inner_comm x u).trans hxu
  have hvx : ⟪v,x⟫ = 0 := (real_inner_comm x v).trans hv
  simp only [transport,velocity,inner_add_right,inner_add_left,inner_sub_right,
    inner_sub_left,real_inner_smul_right,real_inner_smul_left,hxu,hux,hvx,
    real_inner_comm u v,real_inner_self_eq_norm_sq,hx,hu,hw]
  linear_combination ⟪u,v⟫ * ⟪u,w⟫ * Real.sin_sq_add_cos_sq t

/-- The diagonal entries vary as the third differential. The derivatives
of the transported tangent vectors are normal to the sphere. -/
theorem transport_entry_deriv
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (u v w : Ambient n) :
    HasDerivAt (fun t => ⟪radii s (arc x u t) (transport x u v t), transport x u w t⟫)
      ⟪fderiv ℝ (radii s) x u v,w⟫ 0 := by
  have hd := (along_arc (dradii_reg hh) u).clm_apply (transport_deriv x u v)
  apply (hd.inner ℝ (transport_deriv x u w)).congr_deriv
  simp only [Function.comp_apply,arc_zero,transport_zero,real_inner_smul_right,
    inner_neg_right,radial_pair ho hh,map_smul,map_neg,radial_zero ho hh,neg_zero,
    smul_zero,add_zero,neg_zero,mul_zero,zero_add]

theorem curvature_in_motion
    {e : OrthonormalBasis (Fin n) ℝ (tang x)} {r : Fin n → ℝ}
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (hk : k ≤ n) (hr : ∀ i, 0 < r i)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (u : Ambient n) :
    HasDerivAt (fun t => matrixCurvature k (frameMatrix s (arc x u t)
      (fun i => transport x u (e i) t)))
      (-curvature k r * ∑ i, logWeight k r i * ⟪fderiv ℝ (radii s) x u (e i),(e i : Ambient n)⟫)
      0 := by
  let A (t : ℝ) := frameMatrix s (arc x u t) (fun i => transport x u (e i) t)
  have hA : A 0 = Matrix.diagonal r := by
    simpa only [A,arc_zero,transport_zero] using frameMatrix_diag e he
  apply matrixCurvature_deriv (A := A) hk hr hA
  · intro i j
    exact (transport_entry_deriv ho hh u (e j) (e i)).differentiableAt
  · intro i
    exact transport_entry_deriv ho hh u (e i) (e i)

theorem equation_in_motion
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x) (hk : k ≤ n) (hp : Prescribed k p f s)
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) (t : ℝ) :
    f (arc x u t) * (s (arc x u t) ^ (p - 1)) * matrixCurvature k
      (frameMatrix s (arc x u t) (fun i => transport x u (e i) t)) = 1 := by
  have hy := norm_arc hx hu hxu t
  obtain ⟨r,hR,hr,he⟩ := hp.2.2.2 _ hy
  have htan (i) : ⟪x,(e i : Ambient n)⟫ = 0 := mem_tang.mp (e i).property
  have hb : Orthonormal ℝ (fun i => transport x u (e i) t) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [transport_inner hx hu hxu (htan i) (htan j)]
    exact e.inner_eq_ite i j
  rw [matrixCurvature_in_frame hk hy ho (hh _ hy) hR hr
    (fun i => transport_tangent hx hu hxu (htan i) t) hb]
  exact he

private theorem scalar_trace {a b d a' b' d' : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : (b' * a ^ (p - 1) + b * (a' * (p - 1) * a ^ (p - 1 - 1))) * d +
      b * a ^ (p - 1) * (-d * d') = 0) :
    d' = (p - 1) * a' / a + b' / b := by
  rw [Real.rpow_sub_one ha.ne' (p - 1)] at he
  have hn := Real.rpow_pos_of_pos ha (p-1)
  field_simp at he ⊢
  rw [mul_zero] at he
  have he' := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hn.ne' hd.ne')
  linarith only [he']

theorem differentiate_equation_unit
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x) (hk : k ≤ n) (hp : Prescribed k p f s)
    (hx : ‖x‖ = 1) (hf : DifferentiableAt ℝ f x) (hf' : 0 < f x)
    (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0)
    {e : OrthonormalBasis (Fin n) ℝ (tang x)} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) :
    ∑ i, logWeight k r i * ⟪fderiv ℝ (radii s) x u (e i),(e i : Ambient n)⟫ =
      (p - 1) * fderiv ℝ s x u / s x + fderiv ℝ f x u / f x := by
  have hs : 0 < s x := hp.2.1 _ hx
  have ha := along_arc hf u
  have hb := (along_arc ((hh x hx).differentiableAt (by simp)) u).rpow_const
    (p := p - 1) (Or.inl (by simpa using hs.ne'))
  have hc := curvature_in_motion ho (hh _ hx) hk hr he u
  have h0 := ((ha.fun_mul hb).fun_mul hc).congr_of_eventuallyEq
    (f₁ := fun _ => 1) (Eventually.of_forall fun t =>
      (equation_in_motion ho hh hk hp hx hu hxu e t).symm)
  have heq := h0.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp only [Function.comp_apply,arc_zero,transport_zero,frameMatrix_diag e he,
    matrixCurvature_diag hk hr] at heq
  exact scalar_trace hs hf' (curvature_pos hk hr) heq

/-- The spatial derivative of (2.1) in any tangent direction, divided by F. -/
theorem differentiate_equation
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x) (hk : k ≤ n) (hp : Prescribed k p f s)
    (hx : ‖x‖ = 1) (hf : DifferentiableAt ℝ f x) (hf' : 0 < f x)
    (hxu : ⟪x,u⟫ = 0)
    {e : OrthonormalBasis (Fin n) ℝ (tang x)} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) :
    ∑ i, logWeight k r i * ⟪fderiv ℝ (radii s) x u (e i),(e i : Ambient n)⟫ =
      (p - 1) * fderiv ℝ s x u / s x + fderiv ℝ f x u / f x := by
  by_cases hu : u = 0
  · simp [hu]
  have h := differentiate_equation_unit ho hh hk hp hx hf hf'
    (norm_smul_inv_norm (𝕜 := ℝ) hu) (by rw [real_inner_smul_right,hxu,mul_zero]) hr he
  apply mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hu))
  simp only [map_smul,show ∀ (c : ℝ) (A : Ambient n →L[ℝ] Ambient n) v, (c • A) v = c • A v from fun _ _ _ => rfl,
    real_inner_smul_left,
    smul_eq_mul] at h
  rw [Finset.mul_sum,mul_add]
  simp_rw [mul_left_comm ‖u‖⁻¹ (logWeight _ _ _),← mul_div_assoc,
    mul_left_comm ‖u‖⁻¹ (p-1)]
  exact h

end PrescribedLp.Gradient

