import PrescribedLp.ChainFour

/-! # The exponential and the logarithm at the two constant functions -/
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


theorem Within4.identity_deriv (h : Within4 U w) (hα : α ≤ 1) (ho : IsOpen U)
    (hf : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t)
    (hd : ∀ p : RoundSphere n, HasDerivAt φ 1 (realize4 n α w p)) :
    HasFDerivAt (comp4 φ) (ContinuousLinearMap.id ℝ _) w := by
  let L := fderiv ℝ (comp4 φ) w
  have hL : HasFDerivAt (comp4 φ) L w := (h.differentiable hα ho hf).hasFDerivAt
  have he : L = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro z
    apply realize4_inj
    intro p
    have hh := (eval4 α p).hasFDerivAt.comp w hL
    have he' : HasFDerivAt (eval4 α p ∘ comp4 φ) (eval4 α p) w := by
      have hh' := (hd p).comp_hasFDerivAt_of_eq w (eval4 α p).hasFDerivAt (eval4_eq w p).symm
      rw [one_smul] at hh'
      apply hh'.congr_of_eventuallyEq
      filter_upwards [h.near ho] with u hu
      rw [Function.comp_apply,Function.comp_apply,eval4_eq,eval4_eq,hu.eval hα hf]
    rw [← eval4_eq,← eval4_eq]
    exact DFunLike.congr_fun (hh.unique he') z
  exact he ▸ hL

theorem exp4_smooth (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
    ContDiffAt ℝ ∞ Real.exp t := Real.contDiff_exp.contDiffAt

theorem log4_smooth (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    ContDiffAt ℝ ∞ Real.log t := Real.contDiffAt_log.mpr (ne_of_gt ht)

theorem any_four (w : C4 n α) : Within4 univ w := fun _ => mem_univ _

theorem exp4_continuous (n : ℕ) (hα : α ≤ 1) :
    Continuous (comp4 (n:=n) (α:=α) Real.exp) :=
  continuous_iff_continuousAt.mpr fun w =>
    ((any_four w).differentiable hα isOpen_univ exp4_smooth).continuousAt

theorem exp4_deriv (n : ℕ) (hα : α ≤ 1) :
    HasFDerivAt (comp4 (n:=n) (α:=α) Real.exp) (ContinuousLinearMap.id ℝ _) 0 := by
  apply (any_four _).identity_deriv hα isOpen_univ exp4_smooth
  intro p
  simpa only [map_zero,Pi.zero_apply,Real.exp_zero] using Real.hasDerivAt_exp (realize4 n α 0 p)

variable {e : C4 n α}

theorem at_one (he : ∀ p : RoundSphere n, realize4 n α e p = 1) : Within4 (Ioi 0) e :=
  fun p => by rw [he,mem_Ioi]; exact zero_lt_one

theorem log4_deriv (hα : α ≤ 1) (he : ∀ p : RoundSphere n, realize4 n α e p = 1) :
    HasFDerivAt (comp4 Real.log) (ContinuousLinearMap.id ℝ _) e := by
  apply (at_one he).identity_deriv hα isOpen_Ioi log4_smooth
  intro p
  rw [he]
  simpa only [inv_one] using Real.hasDerivAt_log one_ne_zero

theorem exp4_zero (hα : α ≤ 1) (he : ∀ p : RoundSphere n, realize4 n α e p = 1) :
    comp4 Real.exp 0 = e := by
  apply realize4_inj
  intro p
  rw [(any_four _).eval hα exp4_smooth,he,map_zero,Pi.zero_apply,Real.exp_zero]

theorem log4_one (hα : α ≤ 1) (he : ∀ p : RoundSphere n, realize4 n α e p = 1) :
    comp4 Real.log e = 0 := by
  apply realize4_inj
  intro p
  rw [(at_one he).eval hα log4_smooth,he,map_zero,Pi.zero_apply,Real.log_one]

end PrescribedLp.Spherical
