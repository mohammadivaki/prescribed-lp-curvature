import PrescribedLp.EllipseRadius

/-! # Lemma 2.1 of Hu and Ivaki

Take p in the direction of minimum support and e perpendicular to p.
In the projection onto their plane the midpoint argument places
(±R/(2√(n+1)),0) in the interior. The horizontal semiaxis of the
touching ellipse is R/(4√(n+1)). The curvature estimate on p. 4
is quadratic in this semiaxis.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {n : ℕ} {h : Ambient n → ℝ} {p q : Ambient n} {L : ℝ}

set_option maxHeartbeats 580000

/-- Four times the constant at the end of the proof on p. 4. -/
def constant (n : ℕ) : ℝ := 128 * (n + 1 : ℝ) / √27

theorem constant_pos (n : ℕ) : 0 < constant n := by unfold constant; positivity

theorem lemma_2_1 (hτ : RadiusBounds h L) (hh : ∀ x, ‖x‖ = 1 → ContinuousAt h x)
    (he : SymmetricData h) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < h p)
    (hm : ∀ x, ‖x‖ = 1 → h p ≤ h x) (hM : ∀ x, ‖x‖ = 1 → h x ≤ h q) :
    h q / h p ≤ √(n + 1 : ℝ) ∨ h q ^ 2 / h p ≤ constant n * L := by
  rcases le_or_gt (h q / h p) (√(n + 1 : ℝ)) with hsmall | hbig
  · exact Or.inl hsmall
  right
  obtain ⟨e,he₁,hep,ha⟩ := projection_direction hτ he hp hq hr hM hbig
  obtain ⟨b,hb,hpt⟩ := support_point hτ he he₁ hp hep
  let f := h ∘ arc e p
  have hf (t : ℝ) : h p ≤ f t := hm _ (norm_arc he₁ hp hep t)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (hh _ (norm_arc he₁ hp hep t)).comp (contDiff_arc (m:=2) e p).continuous.continuousAt
  have hsym (t : ℝ) : f (t+π) = f t := by
    have hu : arc e p (t+π) = -arc e p t := by
      simp only [arc,cos_add_pi,sin_add_pi,neg_smul,neg_add]
    exact (congrArg h hu).trans (he _ (norm_arc he₁ hp hep t))
  have hper : Function.Periodic f (2*π) := by
    intro t
    rw [two_mul,← add_assoc,hsym,hsym]
  have hv : f (π/2) = h p := by simp [f,arc]
  let d := h q / √(n + 1 : ℝ) / 2
  have hR : 0 < h q := hr.trans_le (hM p hp)
  have hd : 0 < d := by unfold d; positivity
  have haxis := projection_axis hr hf hsym hpt hb hd (by unfold d; linarith only [ha])
  obtain ⟨hx,hinit⟩ := initial_ellipse hr hf hd haxis
  obtain ⟨B,hB,t,heq,hmin⟩ := contact hc hper hr hv hinit
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB.1
  have ht : 4*(d/2)^2*cos t^2 ≤ f t^2 := by
    have hm' := pow_le_pow_left₀ (by positivity) (hx t) 2
    rw [mul_pow,sq_abs] at hm'
    linarith only [hm']
  obtain ⟨hdiff,hbound⟩ := hτ.on_arc he₁ hp hep
  obtain ⟨htouch,hangle⟩ := ellipse_at_contact hdiff (hbound t).2 (hr.trans_le (hf t))
    hB0 ht heq hmin
  have hL : 0 ≤ L := (hbound t).1.trans (hbound t).2
  have hcurv := radius_constant hB0 hB.2 hr hL hangle htouch
  have eq : 16*(d/2)^2*(n + 1 : ℝ) = h q^2 := by
    unfold d
    rw [div_pow,div_pow,div_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  rw [constant,div_le_iff₀ hr,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [← eq]
  linarith only [mul_le_mul_of_nonneg_right hcurv (by positivity : 0 ≤ (n + 1 : ℝ))]

end PrescribedLp.ChouWang
