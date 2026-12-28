import PrescribedLp.JointLower
import PrescribedLp.JointSections
import PrescribedLp.FourEmbedding

/-! # The logarithmic solution map with values in C⁴ -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ} {γ : ℝ≥0}
  {z : Z} {τ : Z →L[ℝ] ℝ} {b : Z →L[ℝ] Even n α}


def liftHomotopy (k : ℕ) (q : ℝ) (d : H n α ℝ) (t : ℝ) (w : Even n α) : C4 n α :=
  ofEven (homotopy k q d t w)

theorem Problem.lift_eq (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    embed4 n α (liftHomotopy k q d t w) = homotopy k q d t w :=
  ofEven_eq (h.log_regular ((h.solved ht (samples_apply w) h.alpha h.alpha'.le).1))

theorem Problem.joint_field_eq (h : Problem k q g d) (ht : τ z ∈ Icc (0:ℝ) 1)
    (b : Z →L[ℝ] Even n α) :
    ∀ᶠ u in 𝓝 z, ∀ p : RoundSphere n,
      orderThree n α (liftHomotopy k q d (τ u) (b u)) p =
        dRight (jointHess k q d τ b) (u,p.val) ∧
      orderFour n α (liftHomotopy k q d (τ u) (b u)) p =
        dRight (dRight (jointHess k q d τ b)) (u,p.val) := by
  filter_upwards [h.joint_near ht b] with u hu p
  let w := liftHomotopy k q d (τ u) (b u)
  have he : read4 n α (asJet w) = read n α (homotopy k q d (τ u) (b u)) :=
    promote_func (h.log_regular hu)
  have h₃ := third_at (asJet w) (point_ne p)
  have h₄ := fourth_at (asJet w) (point_ne p)
  rw [he,field_coe] at h₃ h₄
  exact ⟨h₃.symm,h₄.symm⟩

theorem Problem.joint_four (h : Problem k q g d) (ht : τ z ∈ Icc (0:ℝ) 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hm : m ≤ 1) (hb : ClassOn (m+2) β (reading b)) :
    ContinuousAt (fun u => liftHomotopy k q d (τ u) (b u)) z ∧
      (m = 1 → DifferentiableAt ℝ (fun u => liftHomotopy k q d (τ u) (b u)) z) := by
  let F (u : Z) := liftHomotopy k q d (τ u) (b u)
  have h₀ : DifferentiableAt ℝ (fun u => embed4 n α (F u)) z := by
    refine (h.joint_lower ht b).congr_of_eventuallyEq ?_
    filter_upwards [h.joint_near ht b] with u hu
    exact ofEven_eq (h.log_regular hu)
  obtain ⟨h₃,h₄⟩ := h.joint_sections (a₃:=fun u => orderThree n α (F u))
    (a₄:=fun u => orderFour n α (F u)) ht hβ hβ' hm hb (h.joint_field_eq ht b)
  constructor
  · apply (inspect4 n α).isometry.isEmbedding.isInducing.continuousAt_iff.mpr
    exact h₀.continuousAt.prodMk_nhds (h₃.continuousAt.prodMk_nhds h₄.continuousAt)
  · intro hm'
    subst m
    apply differentiable_into_isometry (G:=FourData n α) (f:=F) (inspect4 n α)
    exact h₀.prodMk ((h₃.differentiableAt (by simp)).prodMk (h₄.differentiableAt (by simp)))


end PrescribedLp.Spherical
