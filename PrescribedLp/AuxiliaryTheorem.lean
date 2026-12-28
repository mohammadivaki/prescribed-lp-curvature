import PrescribedLp.HighContinuation
import PrescribedLp.Bootstrap

/-! # Theorem 3.3 for fixed positive data -/

open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {q A m M : ℝ} {β : ℝ≥0} {v g s : Ambient n → ℝ}


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def HolderBound (r : ℕ) (δ : ℝ) (s : Ambient n → Y) (C : ℝ) : Prop :=
  (∀ j ≤ r, ∀ x, ‖x‖ = 1 → ‖iteratedFDeriv ℝ j s x‖ ≤ C) ∧
  ∀ x, ‖x‖ = 1 → ∀ y, ‖y‖ = 1 →
    dist (iteratedFDeriv ℝ r s x) (iteratedFDeriv ℝ r s y) ≤ C * dist x y ^ δ

theorem Spherical.ClassOn.bound {s : Ambient n → Y} {r : ℕ} {δ : ℝ} (h : ClassOn r δ s) (hδ : 0 < δ) :
    ∃ C, 0 < C ∧ HolderBound r δ s C := by
  let β : ℝ≥0 := ⟨δ,hδ.le⟩
  have hh : ClassOn 0 β (iteratedFDeriv ℝ r s) := by
    intro x hx
    obtain ⟨C,hC,U,hU,hh⟩ := (h x hx).holder
    refine ⟨(h x hx).cont.iteratedFDeriv_right (by simp),C,hC,U,hU,?_⟩
    intro y hy z hz
    rw [dist_zero_jet]
    exact hh y hy z hz
  obtain ⟨K,hK⟩ := sphere_holder hh
  have hd (j : Fin (r+1)) :
      ∃ B, ∀ x ∈ sphere (0:Ambient n) 1, ‖iteratedFDeriv ℝ j.val s x‖ ≤ B := by
    apply (isCompact_sphere _ _).exists_bound_of_continuousOn
    intro x hx
    exact ((h x (mem_sphere_zero_iff_norm.mp hx)).cont.continuousAt_iteratedFDeriv
      (by exact_mod_cast (show j.val ≤ r by omega))).continuousWithinAt
  choose B hB using hd
  obtain ⟨L,hL⟩ := (finite_range B).bddAbove
  let C := max 1 (max L (K:ℝ))
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro j hj x hx
    exact (hB ⟨j,by omega⟩ x (mem_sphere_zero_iff_norm.mpr hx)).trans
      ((hL (mem_range_self _)).trans (le_max_of_le_right (le_max_left _ _)))
  · intro x hx y hy
    exact (hK.dist_le (mem_sphere_zero_iff_norm.mpr hx) (mem_sphere_zero_iff_norm.mpr hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
        (Real.rpow_nonneg dist_nonneg _))

/-- The Hölder constant may depend on the data. The solution and uniqueness
hold on the sphere and are independent of the chosen extensions. -/
theorem theorem_3_3 (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hv : Positive v) (hg : Positive g) (hv' : Smooth 4 v) (hg' : Smooth 4 g) :
    ∃ s, Auxiliary k q v g s ∧ Ray s ∧
      (∀ w, Auxiliary k q v g w → ∀ x, ‖x‖ = 1 → s x = w x) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn 5 δ s ∧ ∃ C, 0 < C ∧ HolderBound 5 δ s C := by
  have he := eq_3_3_all hk0 hk hq hv hg hv' hg' (right_mem_Icc.mpr zero_le_one)
  simp only [blend_one] at he
  obtain ⟨s,hs,hr,hu,hc⟩ := he
  refine ⟨s,hs,hr,hu,fun δ hδ hδ' => ?_⟩
  exact ⟨hc _ hδ hδ',(hc _ hδ hδ').bound hδ⟩

end PrescribedLp
