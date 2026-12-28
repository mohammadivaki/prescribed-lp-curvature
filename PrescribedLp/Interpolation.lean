import PrescribedLp.AuxiliaryTrace
import PrescribedLp.TraceRadii

/-! # The interpolation inequality used on p. 9 -/

open Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace PrescribedLp
open ChouWang PrescribedLp.Gradient Trace

variable {n k : ℕ} {x u : Ambient n} {s v f : Ambient n → ℝ}
  {q a b d D S C V M : ℝ}

set_option maxHeartbeats 650000

theorem interpolate_line {g : ℝ → ℝ} (hc : ContDiff ℝ 2 g)
    (hS : 0 < S) (hM : 0 ≤ M) (hg : ∀ t, |g t| ≤ S)
    (h₂ : ∀ t, |deriv (deriv g) t| ≤ M) :
    deriv g 0 ^ 2 ≤ 4 * S * M := by
  have hd : ContDiff ℝ 1 (deriv g) := hc.deriv'
  have step (r : ℝ) (hr : 0 < r) : |deriv g 0| * r ≤ S + M*r^2 := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope g (show -r < r by linarith)
      hc.continuous.continuousOn (hc.differentiable (by norm_num)).differentiableOn
    have hu := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (fun x _ => hd.differentiable one_ne_zero x)
      (fun x _ => by rw [Real.norm_eq_abs]; exact h₂ x) (mem_univ t) (mem_univ 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,zero_sub,abs_neg] at hu
    have hu' := hu.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht.1.le,ht.2.le⟩) hM)
    have ht' : |deriv g t| * (r - -r) ≤ S + S := by
      rw [← abs_of_pos (by linarith : 0 < r - -r),← abs_mul,he,
        div_mul_cancel₀ _ (by linarith : r - -r ≠ 0)]
      exact (abs_sub _ _).trans (add_le_add (hg _) (hg _))
    have hh := abs_sub_abs_le_abs_sub (deriv g 0) (deriv g t)
    linarith only [ht',mul_le_mul_of_nonneg_right (hh.trans hu') hr.le]
  rcases eq_or_ne (deriv g 0) 0 with he|he
  · rw [he,zero_pow (by decide)]
    positivity
  have hpos := abs_pos.mpr he
  have h := step (2*S / |deriv g 0|) (by positivity)
  rw [mul_div_cancel₀ _ hpos.ne',div_pow,sq_abs] at h
  have h' : S * deriv g 0 ^ 2 ≤ M * (2*S)^2 := by
    rw [← le_div_iff₀ (sq_pos_of_ne_zero he),← mul_div_assoc] at *
    linarith
  apply le_of_mul_le_mul_left _ hS
  linarith only [h']

/-- In a unit tangent direction, |∇s|² is bounded by four times a C⁰
bound times an upper bound for the norm of the spherical Hessian. -/
theorem sphere_interpolation (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 2 s y)
    (hS : 0 < S) (hM : 0 ≤ M) (hg : ∀ y, ‖y‖ = 1 → |s y| ≤ S)
    (h₂ : ∀ y, ‖y‖ = 1 → ∀ w, ‖w‖ = 1 → ⟪y,w⟫ = 0 → |second s y w| ≤ M)
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0) :
    first s x u ^ 2 ≤ 4*S*M := by
  let g := s ∘ arc x u
  have hc : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun t =>
    (hs _ (norm_arc hx hu hxu t)).comp t (contDiff_arc _ _).contDiffAt
  refine interpolate_line hc hS hM (fun t => hg _ (norm_arc hx hu hxu t)) ?_
  intro t
  have h1 := h₂ _ (norm_arc hx hu hxu t) _ (norm_arc hx hu hxu (t + Real.pi / 2))
    (inner_arc_velocity hx hu hxu t)
  have hshift : s ∘ arc (arc x u t) (arc x u (t + Real.pi / 2)) =
      (fun z => g (z+t)) := by ext; simp only [g, Function.comp_apply, arc_shift]
  have de : deriv (fun z => g (z+t)) = (fun z => deriv g (z+t)) :=
    funext (deriv_comp_add_const g t)
  rwa [second, hshift, de, deriv_comp_add_const,zero_add] at h1

end PrescribedLp
