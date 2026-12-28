import PrescribedLp.EllipseVariation

/-! # The radius of the touching ellipse

At a contact normal x, let X = h(x). The ellipse with squared semiaxes
A and B has radius of curvature AB/X³. Its point of contact satisfies
cos² θ = A⟪q,x⟫²/X² ≤ 1/4 and X² sin² θ ≤ B.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {n : ℕ} {h : Ambient n → ℝ} {p q x v : Ambient n}
  {A B L : ℝ}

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

theorem ellipse_angle {X c : ℝ} (hB : 0 < B) (hA : B < A)
    (he : B + (A-B)*c^2 = X^2) (ha : 4*A*c^2 ≤ X^2) :
    c^2 < 1 ∧ 3*X^2 ≤ 4*B := by
  have hc : 0 ≤ B*c^2 := mul_nonneg hB.le (sq_nonneg _)
  have ht : 3*X^2 ≤ 4*B := by linarith
  refine ⟨?_,ht⟩
  by_contra! h
  linarith only [ha,hA,hB,ht,mul_le_mul_of_nonneg_left h (hB.trans hA).le]

theorem ellipse_at_contact (hτ : RadiusBounds h L) (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hX : 0 < h x) (hB : 0 < B) (hA : B < A) (ha : 4*A*⟪q,x⟫^2 ≤ h x^2)
    (htouch : ellipse q A B x = h x^2) (hmin : ∀ y, ‖y‖ = 1 → ellipse q A B y ≤ h y^2) :
    A*B ≤ h x^3 * L ∧ 3*h x^2 ≤ 4*B := by
  obtain ⟨hc,hs⟩ := ellipse_angle hB hA htouch ha
  obtain ⟨v,hv,hxv,hunit⟩ := ellipse_plane hx hq hc
  have hcircle (t : ℝ) :
      B + (A-B)*(cos t*⟪q,x⟫ + sin t*⟪q,v⟫)^2 ≤ (h ∘ arc x v) t ^2 := by
    simpa only [ellipse,arc,inner_add_right,real_inner_smul_right,Function.comp_apply]
      using hmin _ (norm_arc hx hv hxv t)
  obtain ⟨h₁,h₂⟩ := ellipse_variation (hτ.on_arc hx hv hxv).1 hcircle
    (by simpa only [ellipse,Function.comp_apply,arc_zero] using htouch)
  simp only [Function.comp_apply,arc_zero] at h₁ h₂
  exact ⟨ellipse_radius hX hunit htouch h₁ h₂ (hτ x v hx hv hxv).2.2,hs⟩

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
