import PrescribedLp.TraceHolder
import PrescribedLp.FourSpace

/-! # The uniform norm of each component of a four-jet -/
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


def d3 (s : Ambient n → ℝ) := fderiv ℝ (fderiv ℝ (fderiv ℝ s))
def d4 (s : Ambient n → ℝ) := fderiv ℝ (d3 s)

theorem trace_four (b : Z →L[ℝ] C2 n α) (a : Z →L[ℝ] UniformField n (Third n))
    (c : Z →L[ℝ] UniformField n (Fourth n))
    (h : ∀ u x, x ≠ 0 → ContDiffAt ℝ 4 (lift (b u)) x)
    (ha : ∀ u, ∀ p : RoundSphere n, d3 (lift (b u)) p = a u p)
    (hc : ∀ u, ∀ p : RoundSphere n, d4 (lift (b u)) p = c u p) :
    TracedTo (Subtype.val : RoundSphere n → Ambient n) z 4 (fun w => lift (b w)) := by
  have h₁ (u : Z) (x : Ambient n) (hx : x ≠ 0) :
      ContDiffAt ℝ 3 (fderiv ℝ (lift (b u))) x := (h u x hx).fderiv_right le_rfl
  have h₂ (u : Z) (x : Ambient n) (hx : x ≠ 0) :
      ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (lift (b u)))) x := (h₁ u x hx).fderiv_right le_rfl
  have h₃ (u : Z) (x : Ambient n) (hx : x ≠ 0) :
      ContDiffAt ℝ 1 (d3 (lift (b u))) x := (h₂ u x hx).fderiv_right le_rfl
  refine trace_step (m:=3) (trace_holder (value ∘L b) fun w => lift_coe (b w))
    (fun u x hx => (h u x hx).differentiableAt (by norm_num)) ?_
  refine trace_step (m:=2) (trace_holder (gradient ∘L b) fun w => first_coe (b w))
    (fun u x hx => (h₁ u x hx).differentiableAt (by norm_num)) ?_
  refine trace_step (m:=1) (trace_holder (hessian ∘L b) fun w => second_coe (b w))
    (fun u x hx => (h₂ u x hx).differentiableAt two_ne_zero) ?_
  have hA : Traced (Subtype.val : RoundSphere n → Ambient n)
      (fun w => d3 (lift (b w))) z :=
    ⟨a,a.differentiableAt,Eventually.of_forall fun u p => (ha u p).symm⟩
  refine trace_step (m:=0) hA (fun u x hx => (h₃ u x hx).differentiableAt one_ne_zero) ?_
  exact ⟨c,c.differentiableAt,Eventually.of_forall fun u p => (hc u p).symm⟩

end PrescribedLp.Spherical
