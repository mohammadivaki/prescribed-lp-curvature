import PrescribedLp.ChouWang
import PrescribedLp.Sphere

/-! # Bounds for an even support function from bounds for its principal radii -/

open Metric Filter Set Real
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace PrescribedLp
open ChouWang

variable {n : ℕ} {a L : ℝ} {s : Ambient n → ℝ} {x : Ambient n}

private theorem nonneg_antipodal (h : RadiusBounds s L) (he : SymmetricData s)
    (hn : 0 < n) (hx : ‖x‖ = 1) : 0 ≤ s x := by
  let e := stdOrthonormalBasis ℝ (tang x)
  let i : Fin (Module.finrank ℝ (tang x)) := ⟨0,by rwa [tang_dim hx]⟩
  let v : Ambient n := e i
  have hv : ‖v‖ = 1 := e.norm_eq_one i
  have ht : ⟪x,v⟫ = 0 := mem_tang.mp (e i).property
  let f := s ∘ arc x v
  obtain ⟨hf,hτ⟩ := h.on_arc hx hv ht
  let w (t : ℝ) := deriv f t * sin t - f t * cos t
  let w' (t : ℝ) := (deriv (deriv f) t + f t) * sin t
  have hw (t : ℝ) : HasDerivAt w (w' t) t := by
    have d := (hf.differentiable (by decide) t).hasDerivAt
    have dd := (hf.differentiable_deriv_two t).hasDerivAt
    convert (dd.mul (hasDerivAt_sin t)).sub (d.mul (hasDerivAt_cos t)) using 1
    dsimp [w',f]
    ring
  have hm : MonotoneOn w (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π)
      (fun t _ => (hw t).continuousAt.continuousWithinAt)
      (fun t _ => (hw t).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨hl,hu⟩ := interior_subset ht
    exact mul_nonneg (hτ t).1 (sin_nonneg_of_nonneg_of_le_pi hl hu)
  have hc := hm (left_mem_Icc.mpr pi_pos.le) (right_mem_Icc.mpr pi_pos.le) pi_pos.le
  simp [w,f,arc,he x hx] at hc
  linarith

/-- On each half great circle, integrate (s'' + s) sin t between antipodes. -/
theorem support_between_radii (hn : 0 < n) (hs : Regular s) (he : SymmetricData s)
    (h : ∀ x, ‖x‖ = 1 → ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 →
      radiiForm s s x u ∈ Icc a L) (hx : ‖x‖ = 1) :
    s x ∈ Icc a L := by
  have hl : RadiusBounds (fun x => s x - a) (L-a) := by
    intro y v hy hv ht
    refine ⟨(hs.2 y v hy hv ht).sub contDiffAt_const,?_⟩
    change deriv (deriv (fun t => (s ∘ arc y v) t - a)) 0 + (s y - a) ∈ _
    rw [deriv_sub_const_fun,← add_sub_assoc]
    have hb := h y hy v hv ht
    exact ⟨sub_nonneg.mpr hb.1,sub_le_sub hb.2 le_rfl⟩
  have hu : RadiusBounds (fun x => L - s x) (L-a) := by
    intro y v hy hv ht
    refine ⟨contDiffAt_const.sub (hs.2 y v hy hv ht),?_⟩
    change deriv (deriv (fun t => L - (s ∘ arc y v) t)) 0 + (L - s y) ∈ _
    rw [deriv_const_sub',deriv.fun_neg]
    have hb := h y hy v hv ht
    unfold radiiForm at hb
    constructor <;> linarith only [hb.1,hb.2]
  exact ⟨sub_nonneg.mp (nonneg_antipodal hl (fun y hy => by simp only [he y hy]) hn hx),
    sub_nonneg.mp (nonneg_antipodal hu (fun y hy => by simp only [he y hy]) hn hx)⟩

end PrescribedLp
