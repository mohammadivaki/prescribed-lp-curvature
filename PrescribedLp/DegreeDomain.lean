import PrescribedLp.EvenDimension
import PrescribedLp.CompactFifth
import PrescribedLp.Conjugacy

/-! # The domain of the Leray–Schauder degree on p. 11

In the topology of the even C⁴ space, a set bounded in C⁵ has empty
interior. In particular, zero belongs to the boundary of each C⁵ ball
centered at zero and is fixed by the initial map.
-/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform Finset Module
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 2200
set_option maxSynthPendingDepth 12
set_option synthInstance.maxSize 5000

variable {k : ℕ} {q R : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}

/-- The C⁵ ball considered as a subset of the Banach space on p. 11. -/
def fifthBall (n : ℕ) (α : ℝ≥0) (R : ℝ) : Set (C4 n α) :=
  {u | ∃ M < R, SphereBound 5 (realize4 n α u) M}

theorem fifth_empty_interior (hn : 0 < n) (hα : α < 1)
    {A : Set (C4 n α)} (hR : 0 ≤ R) (hA : ∀ u ∈ A, SphereBound 5 (realize4 n α u) R) :
    interior A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hc := (compact_of_fifth hα hR hA).of_isClosed_subset
    isClosed_closedBall (hsub.trans subset_closure)
  exact infinite_dimension hn hα.le (FiniteDimensional.of_isCompact_closedBall ℝ hε hc)

theorem zero_mem_fifthBall (n : ℕ) (α : ℝ≥0) (hR : 0 < R) :
    (0 : C4 n α) ∈ fifthBall n α R := by
  refine ⟨0,hR,?_⟩
  rw [map_zero]
  refine ⟨fun _ _ _ _ => by simp, fun _ _ => contDiffAt_const,?_⟩
  intro i _ x _
  simp [iteratedFDeriv_zero]

theorem fifthBall_interior (hn : 0 < n) (hα : α < 1) (hR : 0 < R) :
    interior (fifthBall n α R) = ∅ := by
  apply fifth_empty_interior hn hα hR.le
  rintro u ⟨M,hM,hu⟩
  exact ⟨hu.scale,hu.smooth,fun i hi x hx => (hu.bound i hi x hx).trans hM.le⟩

theorem fifthBall_not_open (hn : 0 < n) (hα : α < 1) (hR : 0 < R) :
    ¬ IsOpen (fifthBall n α R) := by
  intro h
  have he := fifthBall_interior hn hα hR
  rw [h.interior_eq] at he
  have hm := zero_mem_fifthBall n α hR
  rw [he] at hm
  exact hm

theorem Problem.initial_on_frontier (h : Problem k q g d) (hR : 0 < R) :
    (0 : C4 n α) ∈ frontier (fifthBall n α R) ∧ phi k q d 0 0 = 0 := by
  rw [frontier,fifthBall_interior h.hn h.alpha' hR,Set.sdiff_empty]
  exact ⟨subset_closure (zero_mem_fifthBall n α hR),h.phi_zero⟩

end PrescribedLp.Spherical
