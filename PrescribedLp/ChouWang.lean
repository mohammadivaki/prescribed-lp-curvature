import PrescribedLp.ChouWangBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The estimate of Chou and Wang (Lemma 2.1)

For a unit direction q of maximum support, R q belongs to the convex
body. We derive the supporting inequalities directly on great circles.
-/

noncomputable section

open scoped InnerProductSpace
open Set Real

namespace PrescribedLp.ChouWang

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q v : E} {h : E → ℝ} {L : ℝ}

/-- The restriction to each great circle is twice continuously differentiable.
For unit tangent vectors, `∇²h(v,v) + h` lies in `[0,L]`. -/
def RadiusBounds (h : E → ℝ) (L : ℝ) : Prop :=
  ∀ p v, ‖p‖ = 1 → ‖v‖ = 1 → ⟪p, v⟫_ℝ = 0 →
    ContDiffAt ℝ 2 (h ∘ arc p v) 0 ∧
    deriv (deriv (h ∘ arc p v)) 0 + h p ∈ Icc 0 L

theorem arc_shift (p v : E) (t a : ℝ) :
    arc (arc p v t) (arc p v (t + π / 2)) a = arc p v (a + t) := by
  simp only [arc, cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
  module

theorem inner_arc_velocity (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0) (t : ℝ) :
    ⟪arc p v t, arc p v (t + π / 2)⟫_ℝ = 0 := by
  have hvp : ⟪v, p⟫_ℝ = 0 := (real_inner_comm p v).trans hpv
  simp only [arc, cos_add_pi_div_two, sin_add_pi_div_two, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, hv, hpv, hvp]
  ring

theorem RadiusBounds.on_arc (hτ : RadiusBounds h L) (hp : ‖p‖ = 1)
    (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫_ℝ = 0) :
    ContDiff ℝ 2 (h ∘ arc p v) ∧
    ∀ t, deriv (deriv (h ∘ arc p v)) t + (h ∘ arc p v) t ∈ Icc 0 L := by
  let f := h ∘ arc p v
  have hs (t : ℝ) :
      ContDiffAt ℝ 2 (fun u => f (u+t)) 0 ∧
      deriv (deriv (fun u => f (u+t))) 0 + f t ∈ Icc 0 L := by
    have hrot := hτ _ _ (norm_arc hp hv hpv t) (norm_arc hp hv hpv (t + π / 2))
      (inner_arc_velocity hp hv hpv t)
    have hshift :
        h ∘ arc (arc p v t) (arc p v (t + π / 2)) = (fun u => f (u+t)) := by
      ext
      simp only [f, Function.comp_apply, arc_shift]
    rw [hshift] at hrot
    exact hrot
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    have ht : ContDiffAt ℝ 2 (fun u => f (u+t)) ((fun u => u-t) t) := by
      simpa only [sub_self] using (hs t).1
    have hr := ht.comp (f := fun u => u-t) t (show ContDiffAt ℝ 2 (fun u => u-t) t from
      contDiffAt_id.sub contDiffAt_const)
    simpa only [Function.comp_def, sub_add_cancel, f] using hr
  · intro t
    have de : deriv (fun u => f (u+t)) = (fun u => deriv f (u+t)) :=
      funext (deriv_comp_add_const f t)
    have hbounds := (hs t).2
    rw [de, deriv_comp_add_const, zero_add] at hbounds
    exact hbounds

/-- The supporting inequality along an arc of length at most π, in either direction. -/
theorem arc_support {f : ℝ → ℝ} {a : ℝ}
    (hreg : ContDiff ℝ 2 f) (hτ : ∀ t, deriv (deriv f) t + f t ∈ Icc 0 L)
    (ha : a ∈ Icc (-π) π) :
    f 0 * cos a + deriv f 0 * sin a ≤ f a := by
  let w (t : ℝ) := f t * cos (a - t) + deriv f t * sin (a - t)
  let w' (t : ℝ) := (deriv (deriv f) t + f t) * sin (a-t)
  have hw (t : ℝ) : HasDerivAt w (w' t) t := by
    have hf := (hreg.differentiable (by decide) t).hasDerivAt
    have hf' := (hreg.differentiable_deriv_two t).hasDerivAt
    have ht := (hasDerivAt_id' t).const_sub a
    convert (hf.mul ht.cos).add (hf'.mul ht.sin) using 1
    dsimp [w']
    ring
  have hwa : w a = f a := by simp [w]
  have hw0 : w 0 = f 0 * cos a + deriv f 0 * sin a := by simp [w]
  rw [← hw0, ← hwa]
  rcases le_total 0 a with ha0 | ha0
  · have hm : MonotoneOn w (Icc 0 a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a)
        (fun t _ => (hw t).continuousAt.continuousWithinAt)
        (fun t _ => (hw t).hasDerivWithinAt) ?_
      intro t ht
      obtain ⟨hl,hr⟩ := interior_subset ht
      exact mul_nonneg (hτ t).1
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hr) (by linarith [ha.2]))
    exact hm (left_mem_Icc.mpr ha0) (right_mem_Icc.mpr ha0) ha0
  · have hm : AntitoneOn w (Icc a 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a 0)
        (fun t _ => (hw t).continuousAt.continuousWithinAt)
        (fun t _ => (hw t).hasDerivWithinAt) ?_
      intro t ht
      obtain ⟨hl,hr⟩ := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (hτ t).1
        (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hl) (by linarith [ha.1]))
    exact hm (left_mem_Icc.mpr ha0) (right_mem_Icc.mpr ha0) ha0

/-- At a maximum the derivative term vanishes. -/
theorem cosine_comparison {f : ℝ → ℝ} {a : ℝ}
    (hreg : ContDiff ℝ 2 f) (hτ : ∀ t, deriv (deriv f) t + f t ∈ Icc 0 L)
    (hd : deriv f 0 = 0) (ha : a ∈ Icc 0 π) :
    f 0 * cos a ≤ f a := by
  simpa only [hd,zero_mul,add_zero] using
    arc_support hreg hτ (a:=a) ⟨(neg_nonpos.mpr pi_pos.le).trans ha.1,ha.2⟩

/-- The orthogonal projection of a unit vector onto the tangent plane. -/
theorem tangent_projection {u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) :
    ⟪p, u - ⟪p, u⟫_ℝ • p⟫_ℝ = 0 ∧
    ‖u - ⟪p, u⟫_ℝ • p‖ ^ 2 = 1 - ⟪p, u⟫_ℝ ^ 2 := by
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  · rw [norm_sub_sq_real, hu, real_inner_smul_right, real_inner_comm p u,
        norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs]
    ring

theorem unit_tangent_of_ne (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : q ≠ p) (hopp : q ≠ -p) :
    ∃ v, ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 := by
  let w := q - ⟪p, q⟫_ℝ • p
  obtain ⟨hw, hw2⟩ := tangent_projection hp hq
  have hwne : w ≠ 0 := by
    intro hz
    change q - ⟪p, q⟫_ℝ • p = 0 at hz
    rw [hz, norm_zero] at hw2
    have he := sub_eq_zero.mp hz
    rcases sq_eq_one_iff.mp (show ⟪p, q⟫_ℝ ^ 2 = 1 by linarith) with hc | hc
    · exact hne (by simpa only [hc, one_smul] using he)
    · exact hopp (by simpa only [hc, neg_one_smul] using he)
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hwne, ?_⟩
  rw [real_inner_smul_right, show ⟪p, w⟫_ℝ = 0 from hw, mul_zero]

theorem exists_arc_to {u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (htan : ∃ v, ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0) :
    ∃ v, ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 ∧ arc p v (arccos ⟪p, u⟫_ℝ) = u := by
  let w := u - ⟪p, u⟫_ℝ • p
  have hc : |⟪p, u⟫_ℝ| ≤ 1 := by simpa [hp, hu] using abs_real_inner_le_norm p u
  obtain ⟨hw, hw2⟩ := tangent_projection hp hu
  have hs : sin (arccos ⟪p, u⟫_ℝ) = ‖w‖ := by
    rw [sin_arccos, ← hw2, Real.sqrt_sq (norm_nonneg _)]
  have he (v : E) (hv : ‖w‖ • v = w) : arc p v (arccos ⟪p, u⟫_ℝ) = u := by
    rw [arc, cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2, hs, hv]
    exact add_sub_cancel _ _
  by_cases hw0 : w = 0
  · obtain ⟨v, hv, hpv⟩ := htan
    exact ⟨v, hv, hpv, he v (by simp [hw0])⟩
  · refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw0, ?_,
      he _ (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0) _)⟩
    rw [real_inner_smul_right, show ⟪p, w⟫_ℝ = 0 from hw, mul_zero]


theorem RadiusBounds.compare (hτ : RadiusBounds h L) (hp : ‖p‖ = 1)
    (htan : ∃ v, ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0)
    (hmax : ∀ x, ‖x‖ = 1 → h x ≤ h p)
    {u : E} (hu : ‖u‖ = 1) :
    h p * ⟪p, u⟫_ℝ ≤ h u := by
  have hc : |⟪p, u⟫_ℝ| ≤ 1 := by simpa [hp, hu] using abs_real_inner_le_norm p u
  obtain ⟨w, hw, hpw, he⟩ := exists_arc_to hp hu htan
  have hd : deriv (h ∘ arc p w) 0 = 0 := by
    exact (arc_max hp hw hpw hmax).deriv_eq_zero
  have hh := hτ.on_arc hp hw hpw
  have hcomp := cosine_comparison hh.1 hh.2 hd
    (show arccos ⟪p, u⟫_ℝ ∈ Icc 0 π from ⟨arccos_nonneg _, arccos_le_pi _⟩)
  simpa only [Function.comp_apply, arc_zero, he, cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2]
    using hcomp

end PrescribedLp.ChouWang
