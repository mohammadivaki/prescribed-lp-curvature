import PrescribedLp.HolderRepresentation
import PrescribedLp.EKApplications

/-! # The data along (3.3) -/

open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {q A m M : ℝ} {β : ℝ≥0} {v g s : Ambient n → ℝ}


theorem Spherical.ClassOn.blend (h : ClassOn 2 β g) (hβ : 0 < β) (hβ' : β ≤ 1) (t : ℝ) :
    ClassOn 2 β (PrescribedLp.blend g t) := by
  intro x hx
  have hh : ContDiff ℝ ((2:WithTop ℕ∞)+1) (fun u : ℝ => t*u+(1-t)) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact HolderRegularAt.smooth_comp (u:=g) (a:=x) (v:=fun u => t*u+(1-t)) (m:=2)
    (NNReal.coe_pos.mpr hβ) (NNReal.coe_le_coe.mpr hβ')
    (hh.contDiffAt (x:=g x)) (h x hx)

theorem field_family (hf : SmoothFamily (blend g)) (hg : Positive g) :
    ∃ a b, 0 < a ∧ 0 < b ∧ ∀ t ∈ Icc (0:ℝ) 1, Field (blend g t) a b := by
  obtain ⟨a,b,ha,hb,h⟩ := hf.bounds (fun _ ht => blend_pos hg ht)
  refine ⟨a,b,ha,hb,fun t ht => field_data_two ha ?_ (fun _ hx => hf.at_param ht hx)⟩
  intro x hx
  obtain ⟨hl,hu,hg',hh⟩ := h t ht x hx
  exact ⟨hl,hu,hg',fun y hy ho => (hh y hy ho).2⟩

namespace Spherical

variable {α : ℝ≥0}

def interpolate (a : H n α ℝ) (t : ℝ) := t • a + HolderSpace.const (1-t)

theorem interpolate_apply {a : H n α ℝ} (h : ∀ p : RoundSphere n, a p = v p)
    (t : ℝ) (p : RoundSphere n) : interpolate a t p = blend v t p := by
  rw [interpolate,HolderSpace.add_apply,HolderSpace.smul_apply,HolderSpace.const_apply,h]
  rfl

theorem interpolate_continuous (a : H n α ℝ) : Continuous (interpolate a) := by
  have hc : Continuous (fun t : ℝ => (HolderSpace.const (1-t) : H n α ℝ)) :=
    HolderSpace.constL.continuous.comp (continuous_const.sub continuous_id)
  exact (continuous_id.smul continuous_const).add hc

def path (a : Pair n α) (t : ℝ) : Pair n α := (interpolate a.1 t,interpolate a.2 t)

theorem path_matches {a : Pair n α} (ha : Matches a v g) (t : ℝ) :
    Matches (path a t) (blend v t) (blend g t) :=
  ⟨interpolate_apply ha.shift t,interpolate_apply ha.datum t⟩

theorem path_continuous (a : Pair n α) : Continuous (path a) :=
  (interpolate_continuous _).prodMk (interpolate_continuous _)

end Spherical

theorem blend_pointwise {t : ℕ → unitInterval} {z : unitInterval} (ht : Tendsto t atTop (𝓝 z))
    (v : Ambient n → ℝ) (x : Ambient n) :
    Tendsto (fun j => blend v (t j) x) atTop (𝓝 (blend v z x)) := by
  have h : Tendsto (fun j => (t j : ℝ)) atTop (𝓝 (z:ℝ)) :=
    (continuous_subtypeVal.tendsto z).comp ht
  exact (h.mul tendsto_const_nhds).add (tendsto_const_nhds.sub h)

end PrescribedLp
