import PrescribedLp.UniformBounds
import PrescribedLp.AuxiliaryLimit

/-! # Smoothing C² data with control of the two derivatives -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

structure CloseJets (f g : Ambient n → ℝ) (ε : ℝ) : Prop where
  val : ∀ x, dist (f x) (g x) ≤ ε
  first : ∀ x, dist (fderiv ℝ f x) (fderiv ℝ g x) ≤ ε
  second : ∀ x, dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x) ≤ ε

def tolerance (a : ℝ) (j : ℕ) := min (a/2) (1/((j:ℝ)+1))

theorem tolerance_pos (ha : 0 < a) (j : ℕ) : 0 < tolerance a j := lt_min (half_pos ha) (by positivity)

theorem tolerance_le (a : ℝ) (j : ℕ) : tolerance a j ≤ 1 :=
  (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < (j:ℝ) + 1)).mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) j]))

theorem tolerance_tendsto (ha : 0 < a) : Tendsto (tolerance a) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (tolerance_pos ha j).le)
    (fun _ => min_le_right _ _)

theorem smoothing_bound (n : ℕ) (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ f : Ambient n → ℝ, Field f a M → ∀ j : ℕ,
      ∃ g, ContDiff ℝ ∞ g ∧ RawField g (a/2) B ∧ CloseJets g (annulus f) (tolerance a j) := by
  obtain ⟨K,hK,hb⟩ := normalized_jet_bound n hM
  let B := max (M+1) (K+1)
  refine ⟨B,hM.trans_le (le_max_of_le_left (by linarith)),fun f hf j => ?_⟩
  obtain ⟨g,-,hg,hc⟩ := approximate_raw hf.smooth (tolerance_pos ha j)
  have he := tolerance_le a j
  refine ⟨g,hg,⟨?_,?_,?_⟩,fun x => (hc x).1,fun x => (hc x).2.1,fun x => (hc x).2.2⟩
  · intro x hx
    have hh := (hc x).1.trans (min_le_left _ _)
    rw [annulus_eq _ hx,Real.dist_eq] at hh
    linarith only [(abs_le.mp hh).1,hf.lower _ hx]
  · intro x hx
    have hh := close_bound (hc x).1 he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,annulus_eq _ hx] at hh
    exact hh.trans (le_max_of_le_left (by linarith only [hf.val _ hx]))
  · intro x hx
    have hj := hb _ hf.toBounds x hx
    have hh := annulus_near f hx
    refine ⟨hg.contDiffAt.of_le (by simp),?_,?_⟩
    · have h₁ := close_bound (hc x).2.1 he
      rw [hh.fderiv_eq] at h₁
      exact h₁.trans (le_max_of_le_right (by linarith only [hj.first]))
    · have h₂ := close_bound (hc x).2.2 he
      rw [hh.fderiv.fderiv_eq] at h₂
      exact h₂.trans (le_max_of_le_right (by linarith only [hj.second]))

theorem tendsto_close {Y : Type} [MetricSpace Y] {U W : ℕ → Y} {y : Y}
    (hu : Tendsto U atTop (𝓝 y)) (h : Tendsto (fun j => dist (W j) (U j)) atTop (𝓝 0)) :
    Tendsto W atTop (𝓝 y) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := h.add (tendsto_iff_dist_tendsto_zero.mp hu)
  rw [zero_add] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) fun j => dist_triangle _ _ _

theorem pointwise_of_close {V' : ℕ → Ambient n → ℝ} (ha : 0 < a)
    (h : ∀ i, CloseJets (V' i) (annulus (V i)) (tolerance a i)) (hv : Pointwise V v) :
    Pointwise V' v := by
  intro x hx
  have he : Tendsto (fun j => dist (V' j x) (V j x)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tolerance_tendsto ha)
      (fun _ => dist_nonneg) fun j => ?_
    simpa only [annulus_eq _ hx] using (h j).val x
  exact tendsto_close (hv x hx) he

end PrescribedLp
