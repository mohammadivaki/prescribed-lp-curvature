import PrescribedLp.SpectrumTrace
import PrescribedLp.Compactness
import TauCeti.Analysis.Holder.Normed

/-! # The space of twice differentiable functions with Hölder Hessian on the sphere

The three entries are the value, differential and Hessian of the extension
of degree zero. Their restrictions to the unit sphere determine the fields
everywhere off the origin. This realization uses the ordinary Hölder norm
on a compact metric space.
-/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical

abbrev Form (n : ℕ) := Ambient n →L[ℝ] ℝ
abbrev Hess (n : ℕ) := Ambient n →L[ℝ] Form n
abbrev Jet (n : ℕ) := ℝ × Form n × Hess n
abbrev H (n : ℕ) (α : ℝ≥0) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  HolderSpace α (RoundSphere n) Y

variable {α : ℝ≥0} {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Ambient n}

def point (x : Ambient n) (hx : x ≠ 0) : RoundSphere n :=
  ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩

theorem point_ne (p : RoundSphere n) : (p : Ambient n) ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_sphere_point p).symm ▸ one_ne_zero)

@[simp] theorem point_coe (p : RoundSphere n) (hp : (p : Ambient n) ≠ 0) :
    point p hp = p :=
  Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_sphere_point p))

theorem point_mul (hx : x ≠ 0) : ‖x‖ • (point x hx : Ambient n) = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

/-- Homogeneous extension of degree -j. -/
def radial (j : ℕ) (u : H n α Y) (x : Ambient n) : Y :=
  (‖x‖⁻¹ ^ j : ℝ) • sphereExtend (u : RoundSphere n → Y) x

theorem radial_eq (j : ℕ) (u : H n α Y) (hx : x ≠ 0) :
    radial j u x = (‖x‖⁻¹ ^ j : ℝ) • u (point x hx) := by
  rw [radial,sphereExtend_of_ne_zero _ hx]
  rfl

@[simp] theorem radial_coe (j : ℕ) (u : H n α Y) (p : RoundSphere n) :
    radial j u p = u p := by simp [radial]

theorem radial_cont (j : ℕ) (u : H n α Y) (hx : x ≠ 0) :
    ContinuousAt (radial j u) x :=
  (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).pow j).smul
    (continuousAt_sphereExtend hx u.continuous.continuousAt))

@[simp] theorem radial_zero (j : ℕ) :
    radial j (0 : H n α Y) = 0 := by
  funext x
  by_cases hx : x = 0
  · simp [hx,radial]
  · simp [radial_eq _ _ hx]

theorem radial_add (j : ℕ) (u v : H n α Y) :
    radial j (u + v) = radial j u + radial j v := by
  funext x
  by_cases hx : x = 0
  · simp [hx,radial]
  · simp [radial_eq _ _ hx,smul_add]

theorem radial_smul (j : ℕ) (t : ℝ) (u : H n α Y) :
    radial j (t • u) = t • radial j u := by
  funext x
  by_cases hx : x = 0
  · simp [hx,radial]
  · simp [radial_eq _ _ hx,smul_comm t]

theorem radial_limit {u : ℕ → H n α Y} {v : H n α Y} (h : Tendsto u atTop (𝓝 v))
    (j : ℕ) {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn (fun i => radial j (u i)) (radial j v) atTop
      {x : Ambient n | r < ‖x‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : Tendsto (fun i => r⁻¹ ^ j * ‖v - u i‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r⁻¹ ^ j)).mul
      ((tendsto_const_nhds (x := v)).sub h).norm
  filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  have hx' := norm_pos_iff.mp (hr.trans hx)
  rw [dist_eq_norm,radial_eq _ _ hx',radial_eq _ _ hx',← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hi
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (le_of_lt hx)) j)
    ((v-u i).norm_apply_le _) (norm_nonneg _) (by positivity)

def valL : H n α (Jet n) →L[ℝ] H n α ℝ :=
  HolderSpace.compLeftL (ContinuousLinearMap.fst ℝ _ _)

def gradL : H n α (Jet n) →L[ℝ] H n α (Form n) :=
  HolderSpace.compLeftL ((ContinuousLinearMap.fst ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _))

def hessL : H n α (Jet n) →L[ℝ] H n α (Hess n) :=
  HolderSpace.compLeftL ((ContinuousLinearMap.snd ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem valL_apply (u : H n α (Jet n)) (p : RoundSphere n) :
    valL u p = (u p).1 := by simp [valL]
@[simp] theorem gradL_apply (u : H n α (Jet n)) (p : RoundSphere n) :
    gradL u p = (u p).2.1 := by simp [gradL]
@[simp] theorem hessL_apply (u : H n α (Jet n)) (p : RoundSphere n) :
    hessL u p = (u p).2.2 := by simp [hessL]

def IsJet (u : H n α (Jet n)) : Prop :=
  ∀ x : Ambient n, x ≠ 0 →
    HasFDerivAt (radial 0 (valL u)) (radial 1 (gradL u) x) x ∧
    HasFDerivAt (radial 1 (gradL u)) (radial 2 (hessL u) x) x

def space (n : ℕ) (α : ℝ≥0) : Submodule ℝ (H n α (Jet n)) where
  carrier := {u | IsJet u}
  zero_mem' := by
    intro x _
    simp only [map_zero,radial_zero,Pi.zero_apply]
    exact ⟨hasFDerivAt_const _ _,hasFDerivAt_const _ _⟩
  add_mem' := by
    intro u v hu hv x hx
    rw [map_add,map_add,map_add,radial_add,radial_add,radial_add]
    exact ⟨(hu x hx).1.add (hv x hx).1,(hu x hx).2.add (hv x hx).2⟩
  smul_mem' := by
    intro t u hu x hx
    rw [map_smul,map_smul,map_smul,radial_smul,radial_smul,radial_smul]
    exact ⟨(hu x hx).1.const_smul t,(hu x hx).2.const_smul t⟩

theorem space_closed (n : ℕ) (α : ℝ≥0) : IsClosed (space n α : Set (H n α (Jet n))) := by
  apply IsSeqClosed.isClosed
  intro a u ha hu x hx
  let r := ‖x‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hx)
  have ho : IsOpen {y : Ambient n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi : x ∈ {y : Ambient n | r < ‖y‖} := half_lt_self (norm_pos_iff.mpr hx)
  have hn (y : Ambient n) (hy : r < ‖y‖) := norm_pos_iff.mp (hr.trans hy)
  have h₀ := radial_limit ((valL.continuous.tendsto _).comp hu) 0 hr
  have h₁ := radial_limit ((gradL.continuous.tendsto _).comp hu) 1 hr
  have h₂ := radial_limit ((hessL.continuous.tendsto _).comp hu) 2 hr
  exact ⟨hasFDerivAt_of_tendstoUniformlyOn ho h₁
    (fun j y hy => (ha j y (hn y hy)).1) (fun _ hy => h₀.tendsto_at hy) hi,
    hasFDerivAt_of_tendstoUniformlyOn ho h₂
    (fun j y hy => (ha j y (hn y hy)).2) (fun _ hy => h₁.tendsto_at hy) hi⟩

abbrev C2 (n : ℕ) (α : ℝ≥0) := ↥(space n α)

instance (n : ℕ) (α : ℝ≥0) : CompleteSpace (C2 n α) :=
  (space_closed n α).completeSpace_coe

end PrescribedLp.Spherical
