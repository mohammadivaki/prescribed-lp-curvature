import PrescribedLp.PostFour

/-! # The chain rule in C⁴ -/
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

variable {φ : ℝ → ℝ} {w : C4 n α} {U : Set ℝ}


theorem Within4.view_comp (h : Within4 U w) (hα : α ≤ 1) (ho : IsOpen U)
    (hf : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t) :
    view n α (embed4 n α (comp4 φ w)) =
      compose (jetComp φ) (view n α (embed4 n α w)) ∧
    ContDiffAt ℝ ∞ (compose (jetComp (n:=n) φ) (α:=α) (X:=RoundSphere n))
      (view n α (embed4 n α w)) := by
  let a := view n α (embed4 n α w)
  have he (p : RoundSphere n) : SmoothNear (jetComp φ) (a p) := by
    have hu : (a p).1 ∈ U := by
      unfold a
      rw [view_apply]
      exact h p
    have hh := continuous_fst.continuousAt.eventually (ho.eventually_mem hu)
    exact hh.mono fun j hj => jetComp_smooth _ (hf _ hj)
  obtain ⟨hd,hc⟩ := compose_local he
  refine ⟨?_,hd⟩
  apply HolderSpace.ext
  intro p
  have hp := hc p
  unfold a at hp
  rw [hp,view_apply,view_apply]
  have hg := jetComp_eq (realize4_smooth w (point_ne p) |>.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4))
    ((hf _ (h p)).of_le (by simp))
  refine Eq.trans ?_ hg.symm
  have hx := h.eq hα hf p
  exact Prod.ext hx.eq_of_nhds (Prod.ext hx.fderiv_eq hx.fderiv.fderiv_eq)

theorem Within4.differentiable (h : Within4 U w) (hα : α ≤ 1) (ho : IsOpen U)
    (hf : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t) : DifferentiableAt ℝ (comp4 φ) w := by
  have h₀ : DifferentiableAt ℝ (embed4 n α ∘ comp4 φ) w := by
    apply differentiable_into_isometry (view n α)
    have hd := ((h.view_comp hα ho hf).2.differentiableAt (by simp)).comp w
      ((view n α).toContinuousLinearMap ∘L embed4 n α).differentiableAt
    apply hd.congr_of_eventuallyEq
    exact (h.near ho).mono fun u hu => (hu.view_comp hα ho hf).1
  have ht := h.traced hα ho hf
  have h₃ : DifferentiableAt ℝ (orderThree n α ∘ comp4 φ) w :=
    ht.2.2.2.2.2.2.head.realize (Eventually.of_forall fun _ p => (realize4_three _ p).symm)
  have h₄ : DifferentiableAt ℝ (orderFour n α ∘ comp4 φ) w :=
    ht.2.2.2.2.2.2.2.2.head.realize (Eventually.of_forall fun _ p => (realize4_four _ p).symm)
  apply differentiable_into_isometry (G:=FourData n α) (inspect4 n α)
  exact h₀.prodMk (h₃.prodMk h₄)

end PrescribedLp.Spherical
