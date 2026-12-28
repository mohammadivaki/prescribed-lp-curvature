import PrescribedLp.CompactHolder

/-! # Compactness of scalar components of a Hölder function -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 12

def pairing (u : H n α Y) : (Y →L[ℝ] ℝ) →L[ℝ] H n α ℝ :=
  let A : (Y →L[ℝ] ℝ) →ₗ[ℝ] H n α ℝ :=
    { toFun := fun L => HolderSpace.compLeftL L u
      map_add' := by intro L R; ext p; simp
      map_smul' := by intro a L; ext p; simp }
  A.mkContinuous ‖u‖ fun L =>
    ((HolderSpace.compLeftL L).le_of_opNorm_le (HolderSpace.norm_compLeftL_le L) u).trans_eq
      (mul_comm _ _)

theorem pairing_apply (u : H n α Y) (L : Y →L[ℝ] ℝ) (p : RoundSphere n) :
    pairing u L p = L (u p) := HolderSpace.compLeftL_apply _ _ _

/-- Bounded linear functionals on Y send a C^{m,β} function with values in Y
to a relatively compact set in C^{m,α} when α < β. -/
theorem HolderModel.components (M : HolderModel n m 0 α ℝ)
    (hα : 0 < α) (hab : α < β) (hβ : β ≤ 1) (ha : ClassOn m α f) (hb : ClassOn m β f) :
    ∃ T : (Y →L[ℝ] ℝ) →L[ℝ] M.E, IsCompactOperator T ∧
      ∀ L p, M.inc (T L) p = L (f p) := by
  obtain ⟨u,hu⟩ := ha.field hα (hab.le.trans hβ)
  have he (L) (p : RoundSphere n) : pairing u L p = L (f p) := by rw [pairing_apply,hu]
  have hr {γ : ℝ≥0} (h : ClassOn m γ f) (hγ : 0 < γ) (hγ' : γ ≤ 1) (L : Y →L[ℝ] ℝ) :
      ClassOn m γ (radial 0 (pairing u L)) := by
    have hc : ClassOn m γ (L ∘ f) := fun x hx =>
      HolderRegularAt.smooth_comp (v:=L) (u:=f) (NNReal.coe_pos.mpr hγ)
        (NNReal.coe_le_coe.mpr hγ') L.contDiff.contDiffAt (h x hx)
    exact hc.radial hγ hγ' (he L) 0
  obtain ⟨T,hT⟩ := graph_factor (pairing u) M.inc M.injective (fun L =>
    (M.range_iff _).mpr (hr ha hα (hab.le.trans hβ) L))
  refine ⟨T,M.compact_into T hα hab hβ ?_,fun L p => ?_⟩
  · intro L
    rw [hT]
    exact hr hb (hα.trans hab) hβ L
  rw [hT,he]

theorem HolderModel.select (M : HolderModel n m 0 α ℝ)
    (hα : 0 < α) (hab : α < β) (hβ : β ≤ 1) (ha : ClassOn m α f) (hb : ClassOn m β f)
    {L : ℕ → Y →L[ℝ] ℝ} (hL : ∀ i, ‖L i‖ ≤ 1) :
    ∃ (u : ℕ → M.E) (w : M.E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 w) ∧ ∀ i p, M.inc (u i) p = L i (f p) := by
  obtain ⟨T,hT,he⟩ := M.components hα hab hβ ha hb
  obtain ⟨w,_,φ,hφ,ht⟩ := (hT.isCompact_closure_image_closedBall 1).tendsto_subseq
    (x:=fun j => T (L j)) (fun j =>
      subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hL j))))
  exact ⟨T ∘ L,w,φ,hφ,ht,fun i => he (L i)⟩

end PrescribedLp.Spherical
