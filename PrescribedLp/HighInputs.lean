import PrescribedLp.VaryingRadial
import PrescribedLp.LinearizedEquivalence

/-! # The two inputs of the residual in the C³ Hölder space -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient
variable {n k : ℕ} {α : ℝ≥0} {q : ℝ}
  {v g s : Ambient n → ℝ}
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 1800

variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)

def lowInput (i : E.E →L[ℝ] C2 n α) : (F.E × F.E) × E.E →L[ℝ] Input n α :=
  (F.inc.prodMap F.inc).prodMap i

@[simp] theorem lowInput_apply (i : E.E →L[ℝ] C2 n α) (z : (F.E × F.E) × E.E) :
    lowInput E F i z = ((F.inc z.1.1,F.inc z.1.2), i z.2) := rfl

def highBlock (z : (F.E × F.E) × E.E) (x : Ambient n) : Block n :=
  (x,fderiv ℝ (fderiv ℝ (E.read z.2)) x,F.read z.1.1 x)

def highScalars (z : (F.E × F.E) × E.E) (x : Ambient n) : Scalars :=
  (E.read z.2 x,F.read z.1.1 x,F.read z.1.2 x)

variable {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}

theorem highBlock_apply (hi : ∀ w, value (i w) = E.inc w) (hα' : α ≤ 1)
    (z : (F.E × F.E) × E.E) (p : RoundSphere n) :
    highBlock E F z p = blocks hα' (lowInput E F i z) p := by
  have he : lift (i z.2) =ᶠ[𝓝 p.val] E.read z.2 :=
    (eventually_ne_nhds (point_ne p)).mono (E.match_lift (hi z.2).symm)
  rw [highBlock,blocks_apply,lowInput_apply,← he.fderiv.fderiv_eq,second_coe,F.read_apply]
  rfl

theorem highScalars_apply (hi : ∀ w, value (i w) = E.inc w)
    (z : (F.E × F.E) × E.E) (p : RoundSphere n) :
    highScalars E F z p = scalars (lowInput E F i z) p := by
  simp only [highScalars,scalars_apply,lowInput_apply,hi,HolderModel.read_apply]

theorem highBlock_varies (hα : 0 < α) (hα' : α ≤ 1)
    (z : (F.E × F.E) × E.E) : Varies α z 3 (highBlock E F) := by
  have hv := F.varies hα hα' (u:=fun y => y.1.1) (z:=z) (contDiffAt_fst.comp z contDiffAt_fst)
  have hs := E.varies hα hα' (z:=z) contDiffAt_snd
  have hx : ClassOn 3 α (id : Ambient n → Ambient n) :=
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα') fun _ _ => contDiffAt_id
  exact (Varies.const hα hα' z hx).pair (hs.deriv.deriv.pair hv hα hα') hα hα'

theorem highScalars_varies (hα : 0 < α) (hα' : α ≤ 1)
    (z : (F.E × F.E) × E.E) : Varies α z 3 (highScalars E F) := by
  have hv := F.varies hα hα' (u:=fun y => y.1.1) (z:=z) (contDiffAt_fst.comp z contDiffAt_fst)
  have hg := F.varies hα hα' (u:=fun y => y.1.2) (z:=z) (contDiffAt_snd.comp z contDiffAt_fst)
  have hs := E.varies hα hα' (z:=z) contDiffAt_snd
  exact (hs.lower hα' (by decide : 3 ≤ 5)).pair (hv.pair hg hα hα') hα hα'

end PrescribedLp.Spherical
