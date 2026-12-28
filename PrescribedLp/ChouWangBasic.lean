import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! Great circles and the second derivative test for support functions. -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Real

namespace PrescribedLp.ChouWang

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit speed great circle with initial point `p` and initial velocity `v`
for an orthonormal pair `p`, `v`. -/
def arc (p v : E) (t : ℝ) : E := cos t • p + sin t • v

@[simp] theorem arc_zero (p v : E) : arc p v 0 = p := by simp [arc]

theorem contDiff_arc (p v : E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (arc p v) :=
  (Real.contDiff_cos.smul (contDiff_const (c := p))).add
    (Real.contDiff_sin.smul (contDiff_const (c := v)))

variable {p v : E} {h : E → ℝ}

theorem norm_arc (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0) (t : ℝ) :
    ‖arc p v t‖ = 1 := by
  have he : ‖arc p v t‖ ^ 2 = 1 := by
    simp [arc, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hp, hv, hpv,
      real_inner_smul_left, real_inner_smul_right, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (arc p v t)]

theorem second_deriv_nonpos {f : ℝ → ℝ} {a : ℝ} (hmax : IsLocalMax f a)
    (hc : ContinuousAt f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] (fun _ => f a) :=
    (hmax.and hmin).mono fun _ hz => le_antisymm hz.1 hz.2
  have hzero := he.deriv.deriv_eq
  simp at hzero
  exact hpos.ne' hzero

theorem second_deriv_nonneg {f : ℝ → ℝ} {a : ℝ} (hmin : IsLocalMin f a)
    (hc : ContinuousAt f a) : 0 ≤ deriv (deriv f) a := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] (fun _ => f a) :=
    (hmax.and hmin).mono fun _ hz => le_antisymm hz.1 hz.2
  have hzero := he.deriv.deriv_eq
  simp at hzero
  exact hneg.ne hzero

theorem arc_max (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0)
    (hmax : ∀ x, ‖x‖ = 1 → h x ≤ h p) : IsLocalMax (h ∘ arc p v) 0 :=
  Eventually.of_forall fun t => by simpa using hmax _ (norm_arc hp hv hpv t)

theorem arc_min (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0)
    (hmin : ∀ x, ‖x‖ = 1 → h p ≤ h x) : IsLocalMin (h ∘ arc p v) 0 :=
  Eventually.of_forall fun t => by simpa using hmin _ (norm_arc hp hv hpv t)

theorem second_deriv_nonpos_at_max (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0)
    (hmax : ∀ x, ‖x‖ = 1 → h x ≤ h p) (hreg : ContDiffAt ℝ 2 (h ∘ arc p v) 0) :
    deriv (deriv (h ∘ arc p v)) 0 ≤ 0 :=
  second_deriv_nonpos (arc_max hp hv hpv hmax) hreg.continuousAt

theorem second_deriv_nonneg_at_min (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0)
    (hmin : ∀ x, ‖x‖ = 1 → h p ≤ h x) (hreg : ContDiffAt ℝ 2 (h ∘ arc p v) 0) :
    0 ≤ deriv (deriv (h ∘ arc p v)) 0 :=
  second_deriv_nonneg (arc_min hp hv hpv hmin) hreg.continuousAt

end PrescribedLp.ChouWang
