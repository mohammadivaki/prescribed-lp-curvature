/-
The proof of has_derivative adapts ContinuousMap.hasFDerivAt_of_apply
from TauCeti.Analysis.Calculus.ContinuousMap.Basic to a dense set.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license. See LICENSES/Apache-2.0.txt.
-/
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-! # Simultaneous estimates for a sequence of functions

A bounded sequence in a finite-dimensional space extends continuously
to the Stone–Čech compactification of the natural numbers. Its supremum
norm is the norm of the extension. This permits the use of the same
Hölder estimates for a single solution and for a family of solutions.
-/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}

abbrev K := StoneCech ℕ
abbrev Seq (Y : Type) [TopologicalSpace Y] := C(K,Y)

abbrev idx (j : ℕ) : K := stoneCechUnit j

omit [NormedSpace ℝ Y] in
theorem norm_le {a : Seq Y} (hM : 0 ≤ M) (h : ∀ j, ‖a (idx j)‖ ≤ M) : ‖a‖ ≤ M :=
  (a.norm_le hM).mpr fun z => denseRange_stoneCechUnit.induction_on (p:=fun t => ‖a t‖ ≤ M) z
    (isClosed_le a.continuous.norm continuous_const) h

omit [NormedSpace ℝ Y] in
theorem dist_le {a b : Seq Y} (hM : 0 ≤ M) (h : ∀ j, dist (a (idx j)) (b (idx j)) ≤ M) :
    dist a b ≤ M := by
  rw [dist_eq_norm]
  exact norm_le hM fun j => (dist_eq_norm _ _).symm.le.trans (h j)

open Classical in
def pack (u : ℕ → Y) : Seq Y :=
  if h : ∃ v : Seq Y, ∀ j, v (idx j) = u j then h.choose else 0

theorem pack_apply [FiniteDimensional ℝ Y] {u : ℕ → Y} (h : ∀ j, ‖u j‖ ≤ M) (i : ℕ) :
    pack u (idx i) = u i := by
  let B := closedBall (0:Y) M
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let v : ℕ → B := fun j => ⟨u j,mem_closedBall_zero_iff.mpr (h j)⟩
  have hc : Continuous v := continuous_of_discreteTopology
  let w : Seq Y := ⟨Subtype.val ∘ stoneCechExtend hc,
    continuous_subtypeVal.comp (continuous_stoneCechExtend hc)⟩
  have he : ∃ w : Seq Y, ∀ j, w (idx j) = u j :=
    ⟨w,fun j => congrArg Subtype.val (stoneCechExtend_stoneCechUnit hc j)⟩
  rw [pack,dite_eq_left he]
  exact he.choose_spec i

def bundle (F : ℕ → E → Y) (x : E) : Seq Y := pack (fun j => F j x)

def gather (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Seq (E →L[ℝ] Y) →L[ℝ] E →L[ℝ] Seq Y :=
  ((ContinuousLinearMap.compL ℝ E (Seq E) (Seq Y)).flip (ContinuousLinearMap.const ℝ K)) ∘L
    ContinuousMap.applyContinuousLinearMap

@[simp] theorem gather_apply (a : Seq (E →L[ℝ] Y)) (y : E) (t : K) :
    gather E Y a y t = a t y := rfl

theorem has_derivative {f : E → Seq Y} {g : E → Seq (E →L[ℝ] Y)}
    (hf : ∀ᶠ z in 𝓝 x, ∀ j, HasFDerivAt (fun y => f y (idx j)) (g z (idx j)) z)
    (hg : ContinuousAt g x) : HasFDerivAt f (gather E Y (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hf.and (hg.eventually (ball_mem_nhds (g x) hc)))
  filter_upwards [ball_mem_nhds x hδ] with y hy
  refine norm_le (mul_nonneg hc.le (norm_nonneg _)) fun j => ?_
  have hb (z : E) (hz : z ∈ ball x δ) : ‖g z (idx j) - g x (idx j)‖ ≤ c :=
    ((g z - g x).norm_coe_le_norm (idx j)).trans
      (by rw [← dist_eq_norm]; exact (hd hz).2.le)
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hd hz).1 j).hasFDerivWithinAt) hb (mem_ball_self hδ) hy

end PrescribedLp.Uniform
