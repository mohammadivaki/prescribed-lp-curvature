import PrescribedLp.JetConstructor

/-! # Smooth functions in the spherical Hölder spaces -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section

namespace PrescribedLp.Spherical

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {α : ℝ≥0} {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Ambient n → ℝ} {x : Ambient n}

theorem sphere_lipschitz {u : Ambient n → Y}
    (hu : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 1 u x) :
    ∃ K : ℝ≥0, LipschitzOnWith K u (sphere 0 1) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  intro x hx
  obtain ⟨L,V,hV,hL⟩ := (hu x (mem_sphere_zero_iff_norm.mp hx)).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩

theorem scalar_lift {u : Ambient n → Y} (hα : α ≤ 1)
    (hu : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 1 u x) :
    ∃ v : H n α Y, ∀ p : RoundSphere n, v p = u p := by
  obtain ⟨K,hK⟩ := sphere_lipschitz hu
  let v : H n 1 Y := HolderSpace.ofHolderOnWith zero_lt_one isBounded_sphere
    (holderOnWith_one.mpr hK)
  exact ⟨HolderSpace.inclusionL hα v,fun _ => rfl⟩

theorem data_reg (h : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 1 (data f) x := by
  have hd := h.fderiv_right (m:=2) le_rfl
  exact (h.of_le (by norm_num)).prodMk
    ((hd.of_le (by norm_num)).prodMk (hd.fderiv_right (m:=1) le_rfl))

theorem Ray.exists_lift_smooth (h : Ray f) (hα : α ≤ 1)
    (hf : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 f x) :
    ∃ u : C2 n α, ∀ x, x ≠ 0 → lift u x = f x := by
  obtain ⟨K,hK⟩ := sphere_lipschitz (fun x hx => data_reg (hf x hx))
  obtain ⟨u,hu⟩ := h.exists_lift zero_lt_one (holderOnWith_one.mpr hK)
  exact ⟨inclusion hα u,by rwa [inclusion_lift]⟩

theorem extend_ray {f : RoundSphere n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    Ray (sphereExtend f) :=
  ⟨fun _ ha => sphereExtend_smul_of_pos _ ha,
    fun _ hx => contDiffAt_sphereExtend hx (hf _)⟩

theorem smooth_lift (hα : α ≤ 1) {f : RoundSphere n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 3 f) :
    ∃ u : C2 n α, ∀ p : RoundSphere n, value u p = f p := by
  have hr := extend_ray (hf.of_le (m:=2) (by norm_num))
  obtain ⟨u,hu⟩ := hr.exists_lift_smooth hα
    (fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hf _))
  exact ⟨u,fun p => by simpa only [lift_coe,sphereExtend_coe] using hu p (point_ne p)⟩

theorem smooth_value (hα : α ≤ 1) (hf : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 f x) :
    ∃ u : C2 n α, ∀ p : RoundSphere n, value u p = f p := by
  apply smooth_lift hα (f:=f ∘ (Subtype.val : RoundSphere n → Ambient n))
  intro p
  apply ContMDiffAt.comp _ _ (contMDiff_coe_sphere p)
  exact (hf p (norm_sphere_point p)).contMDiffAt

theorem unit_exists (n : ℕ) (hα : α ≤ 1) :
    ∃ u : C2 n α, ∀ p : RoundSphere n, value u p = 1 :=
  smooth_value hα (f:=fun _ => 1) (fun _ _ => contDiffAt_const)

theorem scalar_smooth {f : RoundSphere n → ℝ} (hα : α ≤ 1)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) : ∃ v : H n α ℝ, ∀ p, v p = f p := by
  obtain ⟨u,hu⟩ := scalar_lift (u:=sphereExtend f) hα (fun x hx =>
    contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hf _))
  exact ⟨u,fun p => by simpa only [sphereExtend_coe] using hu p⟩

end PrescribedLp.Spherical
