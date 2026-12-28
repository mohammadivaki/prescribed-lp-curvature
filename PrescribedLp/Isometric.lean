import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Holder.Postcomposition

/-! # Restriction of derivatives to a closed isometrically embedded space -/

open Filter Topology Set
noncomputable section

namespace PrescribedLp.Spherical

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace F] {f : E → F} {x : E}

theorem differentiable_into_isometry (i : F →ₗᵢ[ℝ] G)
    (h : DifferentiableAt ℝ (i ∘ f) x) : DifferentiableAt ℝ f x := by
  let L := fderiv ℝ (i ∘ f) x
  have hr (v : E) : L v ∈ range i := by
    have hc := i.isometry.isClosedEmbedding.isClosed_range
    have ht := hasLineDerivAt_iff_tendsto_slope_zero.mp (h.hasFDerivAt.hasLineDerivAt v)
    apply hc.mem_of_tendsto ht
    filter_upwards with t
    exact ⟨t⁻¹ • (f (x+t • v) - f x),by simp⟩
  choose D hD using hr
  let B : E →ₗ[ℝ] F :=
    { toFun := D
      map_add' := by intro a b; apply i.injective; simp [hD]
      map_smul' := by intro t a; apply i.injective; simp [hD] }
  have hb (v : E) : ‖B v‖ ≤ ‖L‖ * ‖v‖ := by
    change ‖D v‖ ≤ _
    rw [← i.norm_map (D v),hD]
    exact L.le_opNorm v
  let A := B.mkContinuous ‖L‖ hb
  have he (v : E) : i (A v) = L v := hD v
  refine ⟨A,?_⟩
  have hh := h.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh hε] with z hz
  rw [← i.norm_map,map_sub,map_sub,he]
  exact hz

end PrescribedLp.Spherical
