import PrescribedLp.AdmissibleOperator
import Mathlib.Analysis.Normed.Operator.Fredholm.Open

/-! # Homotopy invariance of the index on the admissible set -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 1050000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}

open scoped Manifold
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
  {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}
  {R : (F.E × F.E) × E.E → F.E}

theorem mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t) * a + t * b := by
  rcases ht.1.eq_or_lt with he|he
  · simpa [← he] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos he hb)

theorem Admissible.mix {a b : Input n α} (ha : Admissible a) (hb : Admissible b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Admissible ((1-t) • a + t • b) := by
  constructor
  · intro p
    exact ⟨mix_pos (ha.data p).1 (hb.data p).1 ht,mix_pos (ha.data p).2 (hb.data p).2 ht⟩
  · intro p
    change 0 < value ((1-t) • a.2 + t • b.2) p
    rw [map_add,map_smul,map_smul]
    exact mix_pos (ha.support p) (hb.support p) ht
  intro p hp
  have he : rad ((1-t) • a + t • b) p = (1-t) * rad a p + t * rad b p := by
    change hessian ((1-t) • a.2 + t • b.2) p.1 p.2 p.2 +
      ((1-t) • a.1.1 + t • b.1.1) p.1 = _
    rw [map_add,map_smul,map_smul]
    change ((1-t) * (hessian a.2 p.1 p.2 p.2) + t * (hessian b.2 p.1 p.2 p.2)) +
      ((1-t) * a.1.1 p.1 + t * b.1.1 p.1) = _
    unfold rad
    ring
  exact he.symm ▸ mix_pos (ha.radii p hp) (hb.radii p hp) ht

theorem path_index (T : ℝ → E.E →L[ℝ] F.E) (hc : ContinuousOn T (Icc 0 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, (T t).IsFredholm) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (T t).index = (T 0).index := by
  have hi : ContinuousOn (fun r => (T r).index) (Icc (0:ℝ) 1) :=
    fun r hr => (hf r hr).index_continuousAt.comp_continuousWithinAt (hc r hr)
  exact isPreconnected_Icc.constant hi ht (left_mem_Icc.mpr zero_le_one)

/-- The path interpolates the two shifts, data and support functions.
Every triple along it remains admissible, even before solvability of
the nonlinear problem at intermediate parameters has been established. -/
theorem admissible_index (hi : ∀ w, value (i w) = E.inc w)
    (hk0 : 0 < k) (hk : k ≤ n) (hα : 0 < α) (hα' : α < 1)
    {z₀ : HighInput E F} {L₀ L : E.E →L[ℝ] F.E}
    (ha₀ : Admissible (lowInput E F i z₀)) (ha : Admissible (lowInput E F i z))
    (hL₀ : LinearizesAt E F k q z₀ L₀) (hL : LinearizesAt E F k q z L) :
    L.index = L₀.index := by
  let Z (t : ℝ) := (1-t) • z₀ + t • z
  have hc : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : Admissible (lowInput E F i (Z t)) := by
    unfold Z
    rw [map_add,map_smul,map_smul]
    exact ha₀.mix ha ht
  obtain ⟨T,hd,hT⟩ := operator_on_path E F hi hk0 hk q hα hα' hc hh
  have h₀ : LinearizesAt E F k q z₀ (T 0) := by
    simpa [Z] using (hT 0 (left_mem_Icc.mpr zero_le_one)).1
  have h₁ : LinearizesAt E F k q z (T 1) := by
    simpa [Z] using (hT 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [Linearizes.unique E F hL h₁,Linearizes.unique E F hL₀ h₀]
  exact path_index E F T hd.continuousOn (fun t ht => (hT t ht).2) (right_mem_Icc.mpr zero_le_one)

end PrescribedLp.Spherical
