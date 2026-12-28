import PrescribedLp.EvenJets

/-! # The even C⁴ space of p. 11

To the second jet we adjoin the third and fourth differentials of the
extension homogeneous of degree zero. The two additional entries carry
the uniform norm. We check that the compatibility conditions are closed.
-/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

abbrev Third (n : ℕ) := Ambient n →L[ℝ] Hess n
abbrev Fourth (n : ℕ) := Ambient n →L[ℝ] Third n
abbrev UniformField (n : ℕ) (Y : Type) [NormedAddCommGroup Y] := C(RoundSphere n,Y)
abbrev FourData (n : ℕ) (α : ℝ≥0) :=
  Even n α × UniformField n (Third n) × UniformField n (Fourth n)

/-- Homogeneous extension of a continuous tensor field of degree −j. -/
def fieldAt (j : ℕ) (x : Ambient n) : UniformField n Y →ₗ[ℝ] Y :=
  if hx : x = 0 then 0 else
    (‖x‖⁻¹ ^ j : ℝ) • (ContinuousMap.evalCLM ℝ (point x hx) (M:=Y)).toLinearMap

def field (j : ℕ) : UniformField n Y →ₗ[ℝ] (Ambient n → Y) :=
  LinearMap.pi (fun x => fieldAt j x)

theorem field_eq (j : ℕ) (u : UniformField n Y) (hx : x ≠ 0) :
    field j u x = (‖x‖⁻¹ ^ j : ℝ) • u (point x hx) := by
  change fieldAt j x u = _
  rw [fieldAt,dite_eq_right hx]
  rfl

@[simp] theorem field_coe (j : ℕ) (u : UniformField n Y) (p : RoundSphere n) :
    field j u p = u p := by simp [field_eq _ _ (point_ne p)]

theorem field_cont (j : ℕ) (u : UniformField n Y) (hx : x ≠ 0) :
    ContinuousAt (field j u) x := by
  refine ((((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).pow j).smul
    (continuousAt_sphereExtend hx u.continuous.continuousAt))).congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  change (‖y‖⁻¹ ^ j : ℝ) • sphereExtend (u : RoundSphere n → Y) y = _
  rw [field_eq _ _ hy,sphereExtend_of_ne_zero _ hy]
  rfl

theorem field_limit {u : ℕ → UniformField n Y} {v : UniformField n Y} (h : Tendsto u atTop (𝓝 v))
    (j : ℕ) {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn (fun i => field j (u i)) (field j v) atTop
      {x : Ambient n | r < ‖x‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : Tendsto (fun i => r⁻¹ ^ j * ‖v - u i‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r⁻¹ ^ j)).mul
      ((tendsto_const_nhds (x := v)).sub h).norm
  filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  have hx' := norm_pos_iff.mp (hr.trans hx)
  rw [dist_eq_norm,field_eq _ _ hx',field_eq _ _ hx',← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hi
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (le_of_lt hx)) j)
    ((v-u i).norm_coe_le_norm _) (norm_nonneg _) (by positivity)

def four (n : ℕ) (α : ℝ≥0) : Submodule ℝ (FourData n α) where
  carrier := {u | ∀ x : Ambient n, x ≠ 0 →
    HasFDerivAt (radial 2 (hessian u.1.val)) (field 3 u.2.1 x) x ∧
    HasFDerivAt (field 3 u.2.1) (field 4 u.2.2 x) x}
  zero_mem' := by
    intro x _
    simp only [Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,map_zero,radial_zero,Pi.zero_apply]
    exact ⟨hasFDerivAt_const _ _,hasFDerivAt_const _ _⟩
  add_mem' := by
    intro u v hu hv x hx
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,radial_add,Pi.add_apply]
    exact ⟨(hu _ hx).1.add (hv _ hx).1,(hu _ hx).2.add (hv _ hx).2⟩
  smul_mem' := by
    intro t u hu x hx
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,radial_smul,Pi.smul_apply]
    exact ⟨(hu _ hx).1.const_smul t,(hu _ hx).2.const_smul t⟩

private theorem metric_sequential (E : Type) [NormedAddCommGroup E] :
    SequentialSpace E := inferInstance

private theorem next_pair_complete (n : ℕ) (α : ℝ≥0)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    CompleteSpace (Even n α × UniformField n V × UniformField n (Ambient n →L[ℝ] V)) :=
  inferInstance

theorem four_closed (n : ℕ) (α : ℝ≥0) : IsClosed (four n α : Set (FourData n α)) := by
  let _ : SequentialSpace (FourData n α) := metric_sequential _
  apply IsSeqClosed.isClosed
  intro a u ha hu x hx
  let r := ‖x‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hx)
  have ho : IsOpen {y : Ambient n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi : x ∈ {y : Ambient n | r < ‖y‖} := half_lt_self (norm_pos_iff.mpr hx)
  have hn (y : Ambient n) (hy : r < ‖y‖) := norm_pos_iff.mp (hr.trans hy)
  have h₂ := radial_limit ((hessian.continuous.tendsto _).comp
    ((continuous_subtypeVal.tendsto _).comp hu.fst_nhds)) 2 hr
  have h₃ := field_limit hu.snd_nhds.fst_nhds 3 hr
  have h₄ := field_limit hu.snd_nhds.snd_nhds 4 hr
  exact ⟨hasFDerivAt_of_tendstoUniformlyOn ho h₃
    (fun j y hy => (ha j y (hn y hy)).1) (fun _ hy => h₂.tendsto_at hy) hi,
    hasFDerivAt_of_tendstoUniformlyOn ho h₄
    (fun j y hy => (ha j y (hn y hy)).2) (fun _ hy => h₃.tendsto_at hy) hi⟩

abbrev Even4 (n : ℕ) (α : ℝ≥0) := ↥(four n α)

instance (n : ℕ) (α : ℝ≥0) : CompleteSpace (Even4 n α) := by
  let _ : CompleteSpace (FourData n α) := next_pair_complete n α (Third n)
  exact (four_closed n α).completeSpace_coe

end PrescribedLp.Spherical
