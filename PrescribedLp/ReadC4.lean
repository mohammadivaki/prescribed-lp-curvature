import PrescribedLp.FourEmbedding
import PrescribedLp.TraceFour

/-! # Evaluation of four-jets on the sphere and their spatial derivatives -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {F : Z → Ambient n → Y}


def realize4 (n : ℕ) (α : ℝ≥0) : C4 n α →ₗ[ℝ] (Ambient n → ℝ) :=
  (read n α).comp (embed4 n α).toLinearMap

def eval4 (α : ℝ≥0) (p : RoundSphere n) : C4 n α →L[ℝ] ℝ :=
  (HolderSpace.evalCLM p) ∘L value ∘L (even n α).subtypeL ∘L embed4 n α

theorem eval4_eq (w : C4 n α) (p : RoundSphere n) :
    eval4 α p w = realize4 n α w p :=
  (lift_coe (embed4 n α w).val p).symm

theorem realize4_inj {u v : C4 n α} (h : ∀ p : RoundSphere n,
    realize4 n α u p = realize4 n α v p) : u = v :=
  embed4_injective (even_inj (funext h))

theorem realize4_smooth (u : C4 n α) (hx : x ≠ 0) :
    ContDiffAt ℝ 4 (realize4 n α u) x :=
  read4_reg (asJet u) hx

theorem realize4_three (u : C4 n α) (p : RoundSphere n) :
    d3 (realize4 n α u) p = orderThree n α u p :=
  (third_at (asJet u) (point_ne p)).trans (field_coe _ _ _)

theorem realize4_four (u : C4 n α) (p : RoundSphere n) :
    d4 (realize4 n α u) p = orderFour n α u p :=
  (fourth_at (asJet u) (point_ne p)).trans (field_coe _ _ _)

theorem realize4_trace (u : C4 n α) :
    TracedTo (Subtype.val : RoundSphere n → Ambient n) u 4 (realize4 n α) := by
  let a : C4 n α →L[ℝ] UniformField n (Third n) :=
    { toLinearMap := orderThree n α
      cont := (inspect4 n α).continuous.snd.fst }
  let c : C4 n α →L[ℝ] UniformField n (Fourth n) :=
    { toLinearMap := orderFour n α
      cont := (inspect4 n α).continuous.snd.snd }
  exact trace_four ((even n α).subtypeL ∘L embed4 n α) a c
    (fun w _ hx => realize4_smooth w hx) realize4_three realize4_four

end PrescribedLp.Spherical
