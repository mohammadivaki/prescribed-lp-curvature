import PrescribedLp.Spectrum
import PrescribedLp.Blend
import PrescribedLp.GradientSpectrum

/-!
# Trace of the spherical Hessian

The second derivatives along great circles determine the quadratic form of
the Riemannian Hessian. We apply the spectral theorem to the restriction
of the ambient second derivative and take the trace.
-/

noncomputable section

open Bundle CovariantDerivative InnerProductSpace Set Metric Filter Topology TauCeti
open scoped Gradient Manifold ContDiff RealInnerProductSpace

namespace PrescribedLp

open ChouWang PrescribedLp.Gradient

variable {n : ℕ} {u : Ambient n → ℝ} {x : Ambient n}

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

theorem radiiForm_hessian (hu : ContDiffAt ℝ 2 u x) (v : Ambient n) :
    radiiForm u 0 x v = (fderiv ℝ (fderiv ℝ u) x) v v - fderiv ℝ u x x := by
  let a' := fun t ↦ fderiv ℝ u (arc x v t) (velocity x v t)
  have he : deriv (u ∘ arc x v) =ᶠ[𝓝 0] a' := by
    have hu' : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 u (arc x v t) := by
      apply (arc_deriv x v 0).continuousAt.eventually
      simpa using hu.eventually (by simp)
    filter_upwards [hu'] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (arc_deriv x v t)).deriv
  have hd := (along_arc ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) v)
    |>.clm_apply (velocity_deriv x v)
  rw [radiiForm, he.deriv_eq]
  have hh : HasDerivAt a' ((fderiv ℝ (fderiv ℝ u) x) v v - fderiv ℝ u x x) 0 := by
    apply hd.congr_deriv
    simp [sub_eq_add_neg]
  simp [hh.deriv]

private theorem tangent_spectrum (hu : ContDiffAt ℝ 2 u x) (hx : ‖x‖ = 1) :
    ∃ (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (tang x)),
      HasRadii x (radiiForm u 0 x) r ∧ ∀ a, radiiForm u 0 x (e a) = r a := by
  let L : tang x →ₗ[ℝ] (tang x →L[ℝ] ℝ) :=
    { toFun := fun v ↦ ((fderiv ℝ (fderiv ℝ u) x) v).comp (tang x).subtypeL
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro a v; ext z; simp }
  let T : tang x →ₗ[ℝ] tang x :=
    (InnerProductSpace.toDual ℝ (tang x)).symm.toLinearEquiv.toLinearMap.comp L -
      fderiv ℝ u x x • LinearMap.id
  have heq (v w : tang x) : ⟪T v,w⟫ =
      fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ u x x * ⟪v,w⟫ := by
    change ⟪(InnerProductSpace.toDual ℝ (tang x)).symm (L v) - fderiv ℝ u x x • v,w⟫ = _
    rw [inner_sub_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    rfl
  have hsym : T.IsSymmetric := by
    intro v w
    rw [real_inner_comm (T w) v, heq,heq,real_inner_comm v w,
      hu.isSymmSndFDerivAt (by simp) v.val w.val]
  obtain ⟨r,e,hmono,he,hrep⟩ := spectral_resolution (tang_dim hx) T hsym
  have ht (v : tang x) (hv : ‖v‖ = 1) : radiiForm u 0 x v = ⟪T v,v⟫ := by
    rw [radiiForm_hessian hu,heq,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  refine ⟨r,e,rayleigh hx e hmono (fun v hv ↦ (ht v hv).trans (hrep v)),fun a ↦ ?_⟩
  rw [ht (e a) (e.orthonormal.norm_eq_one a),he,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one,one_pow,mul_one]

/-- At each point the sum of the eigenvalues defined by the Rayleigh
quotient is the round Laplace–Beltrami operator. -/
theorem hasRadii_trace {p : RoundSphere n} (hu : ContDiffAt ℝ 2 u p) :
    ∃ r : Fin n → ℝ, HasRadii p (radiiForm u 0 p) r ∧
      ∑ a, r a = Manifold.laplaceBeltrami (𝓡 n) (u ∘ Subtype.val) p := by
  obtain ⟨r,e,hr,he⟩ := tangent_spectrum hu (norm_sphere_point p)
  let A : TangentSpace (𝓡 n) p ≃ₗᵢ[ℝ] tang p.val := sphereTangentEquiv p
  let b := e.map A.symm
  have hb (a : Fin n) : mvfderiv (𝓡 n) (Subtype.val : RoundSphere n → Ambient n) p (b a) =
      (e a).val := by
    rw [mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv]
    exact congrArg Subtype.val (A.apply_symm_apply (e a))
  refine ⟨r,hr,?_⟩
  rw [Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) _ _ b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← he a, radiiForm_hessian hu, hessian_comp_coe_sphere hu,
    real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one, inner_gradient_left,
    hb, iteratedFDeriv_two_apply]
  rfl



theorem regular_of_contDiffAt (hu : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 u x) :
    Regular u := by
  refine ⟨fun x hx ↦ (hu _ hx).continuousAt,fun x v hx _ _ ↦ ?_⟩
  apply ContDiffAt.comp _ _ (contDiff_arc _ _).contDiffAt
  simpa using hu x hx

theorem sphere_smooth_of_contDiffAt (hu : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 u x) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (u ∘ (Subtype.val : RoundSphere n → Ambient n)) := by
  intro p
  apply ContMDiffAt.comp _ _ (contMDiff_coe_sphere p)
  exact (hu p (norm_sphere_point p)).contMDiffAt

/-- Auxiliary equations are unchanged by changing a regular extension. -/
theorem Auxiliary.replace_support {k : ℕ} {q : ℝ} {s v g : Ambient n → ℝ}
    (h : Auxiliary k q v g s) (hreg : Regular u)
    (hu : ∀ x, ‖x‖ = 1 → s x = u x) : Auxiliary k q v g u := by
  refine ⟨hreg,fun x hx ↦ (h.2.1 _ hx).trans_eq (hu _ hx),fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hp, he⟩ := h.2.2 x hx
  refine ⟨r,hr.congr ?_,hp,?_⟩
  · intro y hy ho
    have hh : s ∘ arc x y = u ∘ arc x y := funext fun t ↦ hu _ (norm_arc hx hy ho t)
    simp only [radiiForm,hh]
  · rwa [← hu x hx]

end PrescribedLp
