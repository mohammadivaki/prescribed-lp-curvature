import PrescribedLp.EllipseContact

/-! # Comparison of radii at first contact in Lemma 2.1

Along the normal circle at the point of contact, the square of the
support function of the ellipse is B + (A-B)(c cos t + d sin t)².
We use its first two derivatives at t = 0.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {A B : ℝ}

set_option maxHeartbeats 580000

theorem ellipse_variation {f : ℝ → ℝ} {c d : ℝ} (hf : ContDiff ℝ 2 f)
    (hmin : ∀ t, B + (A-B) * (cos t*c + sin t*d)^2 ≤ f t^2)
    (he : B + (A-B) * c^2 = f 0^2) :
    f 0 * deriv f 0 = (A-B)*c*d ∧
      (A-B)*(d^2-c^2) ≤ deriv f 0 ^ 2 + f 0 * deriv (deriv f) 0 := by
  let g (t : ℝ) := cos t*c + sin t*d
  let j (t : ℝ) := -sin t*c + cos t*d
  have hg (t : ℝ) : HasDerivAt g (j t) t :=
    ((hasDerivAt_cos t).mul_const c).add ((hasDerivAt_sin t).mul_const d)
  have hj : HasDerivAt j (-c) 0 := by
    convert (((hasDerivAt_sin 0).neg.mul_const c).add
      ((hasDerivAt_cos 0).mul_const d)) using 1
    simp
  let P (t : ℝ) := f t * f t - (A-B) * (g t * g t)
  let D (t : ℝ) := 2 * (f t * deriv f t - (A-B)*(g t * j t))
  have hd (t : ℝ) : HasDerivAt P (D t) t := by
    have hu := (hf.differentiable (by decide) t).hasDerivAt
    convert (hu.mul hu).sub (((hg t).mul (hg t)).const_mul (A-B)) using 1
    unfold D
    ring
  have hp : IsLocalMin P 0 := by
    refine Eventually.of_forall fun t => ?_
    change f 0 * f 0 - (A-B) * (g 0 * g 0) ≤ f t * f t - (A-B) * (g t * g t)
    simp only [g,cos_zero,sin_zero,one_mul,zero_mul,add_zero]
    linarith only [he,hmin t]
  have h₁ := hp.deriv_eq_zero
  have h₂ := second_deriv_nonneg hp (hd 0).continuousAt
  have hD := (((hf.differentiable (by decide) 0).hasDerivAt.mul
    (hf.differentiable_deriv_two 0).hasDerivAt).sub
      (((hg 0).mul hj).const_mul (A-B))).const_mul (2:ℝ)
  change HasDerivAt D _ 0 at hD
  rw [(hd 0).deriv] at h₁
  rw [show deriv P = D from funext (fun t => (hd t).deriv),hD.deriv] at h₂
  simp [D,g,j] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

end PrescribedLp.ChouWang
