import PrescribedLp.HolderRepresentation
import PrescribedLp.UniformRadial

/-! # Hölder fields and their homogeneous extensions -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform
variable {j : ℕ} {x : Ambient n}
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 12


theorem radial_scales (j : ℕ) (u : H n α Y) : Scales j (radial j u) := by
  intro a ha y hy
  rw [radial,radial,norm_smul,Real.norm_of_nonneg ha.le,mul_inv,
    mul_pow,mul_smul,sphereExtend_smul_of_pos _ ha]

theorem radial_smooth {u : H n α Y} (h : ClassOn m β (radial j u)) (hx : x ≠ 0) :
    ContDiffAt ℝ m (radial j u) x := by
  let c := ‖x‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
  have he : ‖c • x‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have hd := (h _ he).cont.comp (f:=fun y => c • y) x (by fun_prop)
  apply (contDiffAt_const (c:=(c⁻¹ ^ j)⁻¹) |>.smul hd).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  change radial j u y = (c⁻¹ ^ j)⁻¹ • radial j u (c • y)
  rw [radial_scales _ _ c hc _ hy,inv_smul_smul₀ (by positivity)]

theorem class_zero_radial (hα : 0 < α) (hα' : α ≤ 1) (j : ℕ) (u : H n α Y) :
    ClassOn 0 α (radial j u) := by
  intro x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hn : x ≠ 0 := point_ne p
  have hu : ball x (2*(1/4)) ∈ 𝓝 x := ball_mem_nhds _ (by norm_num)
  have hb := lift_holder hα' u (ball_outer p)
  have h₀ : HolderRegularAt 0 α (radial 0 u) x := by
    refine ⟨contDiffAt_zero.mpr ⟨_,hu,hb.continuousOn hα⟩,_,NNReal.coe_nonneg (4*‖u‖₊),_,hu,?_⟩
    intro z hz y hy
    rw [dist_zero_jet]
    exact hb.dist_le hz hy
  have h₁ : ContDiffAt ℝ ((0:ℕ)+1) (fun y : Ambient n => (‖y‖⁻¹ ^ j : ℝ)) x :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).pow _
  have hδ' : (α:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα'
  have ht := HolderRegularAt.smooth_comp (v:=fun p : ℝ × Y => p.1 • p.2)
    (NNReal.coe_pos.mpr hα) hδ' (contDiffAt_fst.smul contDiffAt_snd)
    ((HolderRegularAt.of_contDiff hδ' h₁).prod h₀)
  exact ht.congr (Eventually.of_forall fun y => by simp [radial])

theorem ClassOn.field (hf : ClassOn m α f) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ u : H n α Y, ∀ p : RoundSphere n, u p = f p := by
  obtain ⟨K,hK⟩ := sphere_holder (holder_zero_of_higher hα' hf)
  exact ⟨HolderSpace.ofHolderOnWith hα isBounded_sphere hK,fun p => rfl⟩

theorem ClassOn.derivative_field {u : H n α Y} (h : ClassOn (m+1) α (radial j u))
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ v : H n α (Ambient n →L[ℝ] Y), ClassOn m α (radial (j+1) v) ∧
      ∀ x, x ≠ 0 → HasFDerivAt (radial j u) (radial (j+1) v x) x := by
  have ht : ClassOn m α (fderiv ℝ (radial j u)) := fun z hz => (h z hz).deriv
  obtain ⟨v,hv⟩ := ht.field hα hα'
  have hd (z) (hz : z ≠ 0) := (radial_smooth h hz).differentiableAt (by simp)
  have hs := (radial_scales j u).deriv hd
  have he (z) (hz : z ≠ 0) : radial (j+1) v z = fderiv ℝ (radial j u) z := by
    rw [radial_eq _ _ hz,hv]
    exact (hs _ (norm_pos_iff.mpr hz) _ (point_ne (point z hz))).symm.trans
      (congrArg _ (point_mul hz))
  refine ⟨v,fun z hz => (ht z hz).congr ?_,fun z hz => ?_⟩
  · exact (eventually_ne_nhds (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))).mono he
  · rw [he z hz]
    exact (hd z hz).hasFDerivAt

end PrescribedLp.Spherical
