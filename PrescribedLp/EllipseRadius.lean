import PrescribedLp.EllipseVariation

/-! # The radius of the touching ellipse

Let t be the angle of the contact normal and θ the parameter of the
point of contact. The ellipse with squared semiaxes A and B has
support X = f(t) and radius of curvature AB/X³ at this normal.
The supporting line bounds the horizontal points (±2√A,0) of P.
Thus cos² θ = A cos² t / X² ≤ 1/4 and sin² θ = B sin² t / X² ≥ 3/4.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {A B L : ℝ}

set_option maxHeartbeats 580000

theorem ellipse_radius {c d X Y Z : ℝ} (hX : 0 < X)
    (hu : c^2+d^2=1) (he : B + (A-B)*c^2 = X^2)
    (h₁ : X*Y = (A-B)*c*d) (h₂ : (A-B)*(d^2-c^2) ≤ Y^2+X*Z)
    (hl : Z + X ≤ L) : A*B ≤ X^3 * L := by
  have hc : B + (A-B)*d^2 - Y^2 ≤ X*L := by
    linarith only [he,h₂,mul_le_mul_of_nonneg_left hl hX.le]
  calc
    A*B = (B + (A-B)*c^2)*(B + (A-B)*d^2) - ((A-B)*c*d)^2 := by
      linear_combination -B*(A-B) * hu
    _ = X^2 * (B + (A-B)*d^2 - Y^2) := by rw [he,← h₁]; ring
    _ ≤ X^2 * (X*L) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by ring

/-- The tangent comparison on p. 4, expressed in the normal direction t. -/
theorem ellipse_angle {X t : ℝ} (hX : 0 < X)
    (he : B + (A-B)*cos t^2 = X^2) (ha : 4*A*cos t^2 ≤ X^2) :
    3/4 ≤ B * sin t^2 / X^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hX)).mpr
  linarith only [he,ha,congrArg (fun z => B*z) (cos_sq_add_sin_sq t)]

/-- Compare the two support functions in the fixed projection plane. -/
theorem ellipse_at_contact {f : ℝ → ℝ} {t : ℝ} (hf : ContDiff ℝ 2 f)
    (hL : deriv (deriv f) t + f t ≤ L) (hX : 0 < f t) (hB : 0 < B)
    (ha : 4*A*cos t^2 ≤ f t^2) (htouch : B + (A-B)*cos t^2 = f t^2)
    (hmin : ∀ u, B + (A-B)*cos u^2 ≤ f u^2) :
    A*B ≤ f t^3 * L ∧ 3*f t^2 ≤ 4*B := by
  have hs := (le_div_iff₀ (sq_pos_of_pos hX)).mp (ellipse_angle hX htouch ha)
  have hc : 3*f t^2 ≤ 4*B := by
    have hu : sin t^2 ≤ 1 := by linarith only [cos_sq_add_sin_sq t,sq_nonneg (cos t)]
    linarith only [hs,mul_le_mul_of_nonneg_left hu hB.le]
  let g (u : ℝ) := f (u+t)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.add contDiff_const)
  have hcircle (u : ℝ) : B + (A-B)*(cos u*cos t + sin u*(-sin t))^2 ≤ g u^2 := by
    simpa only [g,cos_add,sub_eq_add_neg,mul_neg] using hmin (u+t)
  obtain ⟨h₁,h₂⟩ := ellipse_variation hg hcircle (by simpa only [g,zero_add] using htouch)
  have hd : deriv g = fun u => deriv f (u+t) := funext (deriv_comp_add_const f t)
  rw [hd,deriv_comp_add_const,zero_add] at h₂
  rw [hd] at h₁
  simp only [g,zero_add] at h₁ h₂
  have hunit : cos t^2 + (-sin t)^2 = 1 := by rw [neg_sq,cos_sq_add_sin_sq]
  exact ⟨ellipse_radius hX hunit htouch h₁ h₂ hL,hc⟩

theorem radius_constant {r X : ℝ} (hB : 0 < B) (hb : B ≤ r^2) (hr : 0 < r)
    (hL : 0 ≤ L) (hc : 3*X^2 ≤ 4*B) (ht : A*B ≤ X^3*L) :
    √27 * A ≤ 8*r*L := by
  have hcube : √27 * X^3 ≤ 8*B*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith only [pow_le_pow_left₀ (by positivity) hc 3,
      mul_le_mul_of_nonneg_left hb (sq_nonneg B)]
  apply le_of_mul_le_mul_right _ hB
  linarith only [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 27),
    mul_le_mul_of_nonneg_right hcube hL]

end PrescribedLp.ChouWang
