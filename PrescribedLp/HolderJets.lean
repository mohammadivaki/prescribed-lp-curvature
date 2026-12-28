import PrescribedLp.HolderSelection
import PrescribedLp.Closedness

/-! # Convergence of the second derivatives on the sphere -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 12

theorem HolderModel.jet_limit (M : HolderModel n m 0 α ℝ)
    (hm : 3 ≤ m) (hα' : α ≤ 1) {u : ℕ → M.E} {w : M.E}
    (ht : Tendsto u atTop (𝓝 w)) : JetLimit (M.read ∘ u) (M.read w) := by
  obtain ⟨L,hL⟩ := M.two_map hm hα'
  have he (z) : lift (L z) = M.read z := by
    funext y
    rw [lift_eq,hL,read,radial,pow_zero,one_smul]
  intro x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hc : Continuous (fun z : M.E => (L z).val p) :=
    (HolderSpace.evalCLM (α:=α) (Y:=Jet n) p).continuous.comp
      (continuous_subtypeVal.comp L.continuous)
  have hc' : Continuous (fun z : M.E => data (M.read z) x) := by
    convert hc using 1
    ext z : 1
    rw [jet_at,he]
    rfl
  have hl := (hc'.tendsto w).comp ht
  exact ⟨hl.fst_nhds,hl.snd_nhds.fst_nhds,tendsto_iff_norm_sub_tendsto_zero.mp hl.snd_nhds.snd_nhds⟩

end PrescribedLp.Spherical
