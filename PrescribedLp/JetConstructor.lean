import PrescribedLp.SphereC2

/-! # The two-jet of a spherical function -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical

variable {α : ℝ≥0} {n : ℕ} {x : Ambient n}
    {f : Ambient n → ℝ} {a : ℝ}

def data (f : Ambient n → ℝ) (x : Ambient n) : Jet n :=
  (f x,fderiv ℝ f x,fderiv ℝ (fderiv ℝ f) x)

structure Ray (f : Ambient n → ℝ) : Prop where
  scale : ∀ a : ℝ, 0 < a → ∀ x, f (a • x) = f x
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 f x

theorem Ray.first (h : Ray f) (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ f (a • x) = a⁻¹ • fderiv ℝ f x := by
  have hd := ((h.smooth _ (smul_ne_zero ha.ne' hx)).differentiableAt two_ne_zero).hasFDerivAt.comp
    (f:=fun y => a • y) x ((hasFDerivAt_id x).const_smul a)
  have he : f ∘ (fun y => a • y) =ᶠ[𝓝 x] f := Eventually.of_forall (h.scale a ha)
  have hh := hd.unique (((h.smooth _ hx).differentiableAt two_ne_zero).hasFDerivAt.congr_of_eventuallyEq he)
  rw [← hh]
  ext v
  simp [ha.ne']

theorem Ray.second (h : Ray f) (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ (fderiv ℝ f) (a • x) = a⁻¹ ^ 2 • fderiv ℝ (fderiv ℝ f) x := by
  have hd (z) (hz : z ≠ 0) :=
    (((h.smooth z hz).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := (hd _ (smul_ne_zero ha.ne' hx)).comp (f:=fun y => a • y)
    x ((hasFDerivAt_id x).const_smul a)
  have he : fderiv ℝ f ∘ (fun y => a • y) =ᶠ[𝓝 x] a⁻¹ • fderiv ℝ f :=
    (eventually_ne_nhds hx).mono fun _ hy => h.first hy ha
  have hh := h₁.unique (((hd _ hx).const_smul a⁻¹).congr_of_eventuallyEq he)
  ext v w
  have h' := DFunLike.congr_fun (DFunLike.congr_fun hh v) w
  simp at h' ⊢
  field_simp at h' ⊢
  linarith

theorem Ray.radial_val (h : Ray f) {u : H n α (Jet n)}
    (hu : ∀ p : RoundSphere n, u p = data f p) (hx : x ≠ 0) :
    radial 0 (valL u) x = f x := by
  rw [radial_eq _ _ hx,valL_apply,hu,pow_zero,one_smul]
  exact (h.scale ‖x‖ (norm_pos_iff.mpr hx) (point x hx)).symm.trans (congrArg f (point_mul hx))

theorem Ray.radial_grad (h : Ray f) {u : H n α (Jet n)}
    (hu : ∀ p : RoundSphere n, u p = data f p) (hx : x ≠ 0) :
    radial 1 (gradL u) x = fderiv ℝ f x := by
  rw [radial_eq _ _ hx,gradL_apply,hu,pow_one]
  exact (h.first (point_ne (point x hx)) (norm_pos_iff.mpr hx)).symm.trans
    (congrArg (fderiv ℝ f) (point_mul hx))

theorem Ray.radial_hess (h : Ray f) {u : H n α (Jet n)}
    (hu : ∀ p : RoundSphere n, u p = data f p) (hx : x ≠ 0) :
    radial 2 (hessL u) x = fderiv ℝ (fderiv ℝ f) x := by
  rw [radial_eq _ _ hx,hessL_apply,hu]
  exact (h.second (point_ne (point x hx)) (norm_pos_iff.mpr hx)).symm.trans
    (congrArg (fderiv ℝ (fderiv ℝ f)) (point_mul hx))

theorem Ray.valid (h : Ray f) {u : H n α (Jet n)}
    (hu : ∀ p : RoundSphere n, u p = data f p) : u ∈ space n α := by
  intro x hx
  rw [h.radial_grad hu hx,h.radial_hess hu hx]
  have hc := h.smooth x hx
  exact ⟨(hc.differentiableAt two_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => h.radial_val hu hy),
    ((hc.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => h.radial_grad hu hy)⟩

theorem Ray.exists_lift (h : Ray f) (hα : 0 < α) {K : ℝ≥0}
    (hh : HolderOnWith K α (data f) (sphere 0 1)) :
    ∃ u : C2 n α, ∀ x, x ≠ 0 → lift u x = f x := by
  let v : H n α (Jet n) := HolderSpace.ofHolderOnWith hα isBounded_sphere hh
  have hv : ∀ p : RoundSphere n, v p = data f p := fun _ => rfl
  exact ⟨⟨v,h.valid hv⟩,fun _ hx => h.radial_val hv hx⟩

theorem lift_ray (u : C2 n α) : Ray (lift u) := by
  refine ⟨fun a ha x => ?_,fun _ hx => lift_reg u hx⟩
  rw [lift_eq,sphereExtend_smul_of_pos _ ha]

end PrescribedLp.Spherical
