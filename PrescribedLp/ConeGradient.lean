import PrescribedLp.ConeDifferential

/-! # The gradient estimate with nonnegative supporting weights -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000

theorem Trace.DataBound.direction (h : DataBound b M) (hx : ‖x‖ = 1)
    (hb : DifferentiableAt ℝ b x) (hxu : ⟪x,u⟫ = 0) :
    (fderiv ℝ b x u / b x) ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  have h₁ := (h _ hx (‖u‖⁻¹ • u) (norm_smul_inv_norm (𝕜 := ℝ) hu)
    (by rw [real_inner_smul_right,hxu,mul_zero])).1
  have hn := norm_pos_iff.mpr hu
  rw [first,(along_arc hb _).deriv,map_smul,smul_eq_mul,mul_div_assoc,abs_mul,
    abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn,mul_comm] at h₁
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2

theorem SpeedEquation.gradient_at_maximum (h : SpeedEquation F p b s)
    (hc : ConcaveSpeed F) (hp : 0 < p) (hp' : p < 1)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hx : ‖x‖ = 1) (hb : DifferentiableAt ℝ b x) (hb' : 0 < b x) (hM : DataBound b M)
    (hmax : ∀ y, ‖y‖ = 1 → ‖gradient s y‖ ^ 2 / s y ^ p ≤ ‖gradient s x‖ ^ 2 / s x ^ p) :
    ‖gradient s x‖ ^ 2 ≤ beta (p+1) 1 p M * s x ^ 2 := by
  have hs := h.positive _ hx
  obtain ⟨r,hR,hr,hF⟩ := h.equation _ hx
  obtain ⟨e,he⟩ := principal_frame hx ho (hh _ hx) hR
  obtain ⟨w,hw⟩ := hc.upper_plane hr
  have hpos := hc.positive r hr
  have hw' (i) := div_nonneg (hw.nonneg i) hpos.le
  have hE : ∑ i, w i / F r * r i = ((1 : ℕ) : ℝ) := by
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div,hw.touch,div_self hpos.ne',Nat.cast_one]
  have hdf := h.differentiate hc hw hF ho hh hx hb hb' (tangent_orth ho (hh _ hx) hx) he
  rw [tangential_deriv ho (hh _ hx) hx] at hdf
  have hA := norm_gradient_sq ho (hh _ hx) hx
  refine Gradient.estimate_at_maximum (sq_nonneg _) hA
    (hM.direction hx hb (tangent_orth ho (hh _ hx) hx)) (by norm_num; linarith) ?_
  refine weighted_trace (t := fun i =>
    ⟪fderiv ℝ (radii s) x (tangential s x) (e i),(e i : Ambient n)⟫)
    hs hA hw' hE (by rw [add_sub_cancel_right]; exact hdf) ?_
  intro i
  exact directional_inequality hp (by linarith) ho (hh _ hx) hx hs (e.norm_eq_one i)
    (mem_tang.mp (e i).property) (he i) hmax

theorem SpeedEquation.gradient_bound (h : SpeedEquation F p b s)
    (hc : ConcaveSpeed F) (hp : 0 < p) (hp' : p < 1)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hb : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 b x) (hb' : Positive b) (hM : DataBound b M)
    (hR : ∀ x, ‖x‖ = 1 → s x ≤ R) :
    ∀ x, ‖x‖ = 1 → ‖gradient s x‖ ^ 2 / s x ^ p ≤ beta (p+1) 1 p M * R ^ (2 - p) := by
  have ha : 0 < p+1-1-((1:ℕ):ℝ)*p/2 := by norm_num; linarith
  obtain ⟨y,hy,hmax⟩ := sphere_max (f := fun z => ‖gradient s z‖ ^ 2 / s z ^ p)
    fun z hz => ((grad_reg (hh _ hz)).continuousAt.norm.pow 2).div
      ((hh _ hz).continuousAt.rpow_const (Or.inl (h.positive _ hz).ne'))
      (Real.rpow_pos_of_pos (h.positive _ hz) p).ne'
  have he := h.gradient_at_maximum hc hp hp' ho hh hy
    ((hb _ hy).differentiableAt (by simp)) (hb' _ hy) hM hmax
  exact fun z hz => (hmax _ hz).trans (power_estimate (h.positive _ hy) (hR _ hy)
    ha hp (by linarith) he)

end PrescribedLp
