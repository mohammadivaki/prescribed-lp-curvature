import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Basic

/-! # The initial interval in the proof of Theorem 3.3 -/

open Metric Filter Topology Set
noncomputable section
namespace PrescribedLp

/-- All parameters up to and including a belong to S. -/
def initialInterval (S : Set unitInterval) : Set unitInterval :=
  {a | ∀ t ≤ a, t ∈ S}

theorem initialInterval_open {S : Set unitInterval} (h : IsOpen S) :
    IsOpen (initialInterval S) := by
  apply Metric.isOpen_iff.mpr
  intro a ha
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h a (ha a le_rfl)
  refine ⟨r,hr,fun b hb' t ht => ?_⟩
  rcases le_total t a with hta | hta
  · exact ha _ hta
  apply hb
  rw [mem_ball,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ t from hta))]
  rw [mem_ball,Subtype.dist_eq,Real.dist_eq] at hb'
  exact lt_of_le_of_lt (sub_le_sub (show (t:ℝ) ≤ b from ht) le_rfl) (lt_of_le_of_lt (le_abs_self _) hb')

theorem initialInterval_closed {S : Set unitInterval} (h : IsClosed S) :
    IsClosed (initialInterval S) := by
  have he : initialInterval S = ⋂ t : unitInterval, (fun a => min t a) ⁻¹' S := by
    ext a
    simp only [initialInterval,mem_ofPred_eq,mem_iInter,mem_preimage]
    exact ⟨fun ha t => ha _ (min_le_right t a),fun ha t ht => by
      simpa only [min_eq_left ht] using ha t⟩
  rw [he]
  exact isClosed_iInter fun _ => h.preimage (continuous_const.min continuous_id)

theorem initialInterval_all {S : Set unitInterval} (h₀ : (0:unitInterval) ∈ S)
    (hc : IsClosed S) (ho : IsOpen S) :
    initialInterval S = Set.univ := by
  have h : IsClopen (initialInterval S) := ⟨initialInterval_closed hc,initialInterval_open ho⟩
  apply h.eq_univ
  refine ⟨0,fun t ht => ?_⟩
  have he : t = 0 := le_antisymm ht t.prop.1
  rwa [he]

end PrescribedLp
