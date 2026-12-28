import PrescribedLp.Rays
import PrescribedLp.JetBound

/-! # Uniform C² bounds away from the origin -/

open Metric Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp.EK
open PrescribedLp.Gradient Isotropic Trace ChouWang

variable {n : ℕ} {s : Ambient n → ℝ} {M m : ℝ} {x : Ambient n}

def band (n : ℕ) := {y : Ambient n | 1/4 ≤ ‖y‖ ∧ ‖y‖ ≤ 3}

theorem band_compact (n : ℕ) : IsCompact (band n) := by
  have he : band n = {x : Ambient n | 1/4 ≤ ‖x‖} ∩ closedBall 0 3 := by
    ext x; simp [band]
  rw [he]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem band_ne (hx : x ∈ band n) : x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hx.1)

theorem hessian_norm_le (hs : ContDiffAt ℝ 2 s x) (hM : 0 ≤ M)
    (h : ∀ v, |quad s x v| ≤ M * ‖v‖^2) : ‖fderiv ℝ (fderiv ℝ s) x‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hM fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hM fun v hv => ?_
  have hi : quad s x (u+v) - quad s x (u-v) = 4 * fderiv ℝ (fderiv ℝ s) x u v := by
    simp [quad,(hs.isSymmSndFDerivAt (by simp)).eq v u]
    ring
  have hh := (abs_sub _ _).trans (add_le_add (h (u+v)) (h (u-v)))
  rw [hi,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),← mul_add,
    parallelogram_law_with_norm ℝ,hu,hv] at hh
  rw [Real.norm_eq_abs]
  linarith only [hh]

theorem Bounds.quad_band (h : Bounds s M) (hx : x ∈ band n) (v : Ambient n) :
    |quad (extend s) x v| ≤ 8*M * ‖v‖^2 := by
  have hne := band_ne hx
  have hi := normal_norm hne
  have hm := (abs_nonneg _).trans (h.val _ hi)
  have he := h.smooth.lower (l:=2) (by norm_num)
  rw [he.quad_normal hne, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne))]
  have h1 : ‖x‖⁻¹ ≤ 4 := (inv_le_comm₀ (norm_pos_iff.mpr hne) (by norm_num)).mpr
    (by simpa only [one_div] using hx.1)
  exact (mul_le_mul h1 (h.quad_le hi v) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Bounds.jet (h : Bounds s M) (hx : x ∈ band n) :
    JetBound (extend s) x (8*M) := by
  have hm := (abs_nonneg _).trans (h.val _ (normal_norm (band_ne hx)))
  have hs := (h.smooth.lower (l:=2) (by norm_num)).extend_at (band_ne hx)
  exact ⟨hs,(h.grad_le (band_ne hx)).trans (by linarith only [hm]),
    hessian_norm_le hs (by positivity) (h.quad_band hx)⟩

theorem Bounds.ext_range (h : Bounds s M) (hs : ∀ x, ‖x‖ = 1 → m ≤ s x)
    (hm : 0 ≤ m) (hx : x ∈ band n) :
    extend s x ∈ Icc (m/4) (3*M) := by
  have hi := normal_norm (band_ne hx)
  change ‖x‖ * s (normal x) ∈ _
  constructor
  · rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul hx.1 (hs _ hi) hm (norm_nonneg _)
  · exact mul_le_mul hx.2 (abs_le.mp (h.val _ hi)).2 (hm.trans (hs _ hi)) (by norm_num)

theorem Bounds.mono (h : Bounds s m) (hle : m ≤ M) : Bounds s M :=
  ⟨h.smooth,fun x hx => (h.val x hx).trans hle,fun x hx => (h.grad x hx).trans hle,
    fun x hx u hu ho => (h.hess x hx u hu ho).trans hle⟩

end PrescribedLp.EK
