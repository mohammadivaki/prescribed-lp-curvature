import PrescribedLp.LogSupport

/-! # The logarithmic map with parameter in a Banach space -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ} {γ : ℝ≥0}
  {z : Z} {τ : Z →L[ℝ] ℝ} {b : Z →L[ℝ] Even n α}

theorem Problem.joint_near (h : Problem k q g d) (ht : τ z ∈ Icc (0:ℝ) 1)
    (b : Z →L[ℝ] Even n α) :
    ∀ᶠ u in 𝓝 z, Solves k q (args d (τ u) (samples n α (b u))) (solution k q d (τ u) (b u)) :=
  ((τ.continuous.prodMk b.continuous).tendsto z).eventually (h.solved_near ht (b z))

theorem Problem.joint_lower (h : Problem k q g d) (ht : τ z ∈ Icc (0:ℝ) 1)
    (b : Z →L[ℝ] Even n α) :
    DifferentiableAt ℝ (fun u => homotopy k q d (τ u) (b u)) z := by
  let L := samples n α ∘L b
  let a := fun w => args d (τ w) (L w)
  let U := fun w => solution k q d (τ w) (b w)
  have he := ((expValue_smooth (L z)).1.differentiableAt (by simp)).comp z L.differentiableAt
  have ha : DifferentiableAt ℝ a z :=
    he.prodMk ((τ.differentiableAt.smul (differentiableAt_const d)).add
      (HolderSpace.constL.differentiableAt.comp z
        ((differentiableAt_const (1:ℝ)).sub τ.differentiableAt)))
  have hs : Solves k q (a z) (U z) := (h.joint_near ht b).self_of_nhds
  have hd : DifferentiableAt ℝ U z :=
    (((hs.implicit h.k_pos h.k_le h.hq h.alpha h.alpha').1.differentiableAt (by simp)).comp z ha)
  apply differentiable_into_isometry (view n α)
  apply (((logView_smooth hs.2.2.1).1.differentiableAt (by simp)).comp z hd).congr_of_eventuallyEq
  filter_upwards [h.joint_near ht b] with w hw
  exact view_log hw.2.2.1 (h.of_solved hw).2.2.2

end PrescribedLp.Spherical
