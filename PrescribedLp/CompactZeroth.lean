import PrescribedLp.CompactHolder
import PrescribedLp.LinearRegularity
import TauCeti.Analysis.Holder.Bilinear

/-! # The compact zeroth order term on the higher Hölder spaces -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}

open scoped Manifold
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)

theorem compact_lower (hα : 0 < α) (hα' : α < 1) :
    ∃ B : E.E →L[ℝ] F.E, IsCompactOperator B ∧ ∀ z, F.inc (B z) = E.inc z := by
  have he (z) : ∃ w, F.inc w = E.inc z :=
    (F.range_iff _).mpr ((E.regular z).lower hα'.le (by decide))
  obtain ⟨B,hB⟩ := graph_factor E.inc F.inc F.injective he
  refine ⟨B,F.compact_into B hα hα' le_rfl ?_,hB⟩
  intro z
  rw [hB]
  exact ClassOn.of_smooth (by simp) fun x hx => (E.regular z x hx).cont.of_le (by norm_num)

theorem HolderModel.multiplier (hα : 0 < α) (hα' : α ≤ 1) (hb : ClassOn 3 α b) :
    ∃ A : F.E →L[ℝ] F.E, ∀ w (p : RoundSphere n), F.read (A w) p = b p * F.read w p := by
  obtain ⟨d,hd⟩ := hb.field hα hα'
  let a := (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ d ∘L F.inc
  have he (w) (p : RoundSphere n) : a w p = b p * F.read w p := by
    simp [a,hd]
  have hl (w) : ∃ z, F.inc z = a w := by
    have hc : ClassOn 3 α (fun y => b y * F.read w y) :=
      fun x hx => holder_mul (NNReal.coe_pos.mpr hα) (NNReal.coe_le_coe.mpr hα')
        (hb _ hx) (F.regular w _ hx)
    exact (F.range_iff _).mpr (hc.radial hα hα' (he w) 0)
  obtain ⟨A,hA⟩ := graph_factor a F.inc F.injective hl
  exact ⟨A, fun w p => by rw [F.read_apply,hA,he]⟩

theorem compact_zeroth (hα : 0 < α) (hα' : α < 1) (hb : ClassOn 3 α b) :
    ∃ K : E.E →L[ℝ] F.E, IsCompactOperator K ∧
      ∀ w (p : RoundSphere n), F.read (K w) p = b p * E.read w p := by
  obtain ⟨B,hc,hB⟩ := compact_lower E F hα hα'
  obtain ⟨A,hA⟩ := HolderModel.multiplier F hα hα'.le hb
  refine ⟨A ∘L B,hc.clm_comp A,fun w p => ?_⟩
  rw [ContinuousLinearMap.comp_apply,hA,F.read_apply,hB,E.read_apply]

end PrescribedLp.Spherical
