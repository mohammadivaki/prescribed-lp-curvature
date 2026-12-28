import PrescribedLp.UniformFields

/-! # The inclusion of the even C⁵ space in the even C⁴ space is compact -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Uniform

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 2200
set_option maxSynthPendingDepth 12
set_option synthInstance.maxSize 5000

variable {A : Set (C4 n α)}

theorem third_norm (s : Ambient n → ℝ) (x : Ambient n) :
    ‖d3 s x‖ = ‖iteratedFDeriv ℝ 3 s x‖ := by
  rw [show 3 = 1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one]
  rfl

theorem fourth_norm (s : Ambient n → ℝ) (x : Ambient n) :
    ‖d4 s x‖ = ‖iteratedFDeriv ℝ 4 s x‖ := by
  rw [show 4 = 1+1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
    ← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
  rfl

theorem fifth_norm (s : Ambient n → ℝ) (x : Ambient n) :
    ‖fderiv ℝ (d4 s) x‖ = ‖iteratedFDeriv ℝ 5 s x‖ := by
  rw [show 5 = 1+1+1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
    ← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
  rfl

theorem third_regular {x : Ambient n} (hs : SphereBound 5 s M) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (d3 s) x :=
  (((hs.smooth _ hx).fderiv_right (m:=4) le_rfl).fderiv_right (m:=3) le_rfl).fderiv_right le_rfl

theorem compact_three (hM : 0 ≤ M) (hA : ∀ u ∈ A, SphereBound 5 (realize4 n α u) M) :
    IsCompact (closure (orderThree n α '' A)) := by
  apply compact_derivatives (D:=d3) hM hA realize4_three
  · intro s hs x hx
    rw [third_norm]
    exact hs.bound 3 (by norm_num) _ hx
  intro s hs x hx
  exact ⟨(third_regular hs (outer_ne hx)).differentiableAt two_ne_zero,
    (fourth_norm s x).le.trans (fifth_near hs hx (by norm_num))⟩

theorem compact_four (hM : 0 ≤ M) (hA : ∀ u ∈ A, SphereBound 5 (realize4 n α u) M) :
    IsCompact (closure (orderFour n α '' A)) := by
  apply compact_derivatives (D:=d4) hM hA realize4_four
  · intro s hs x hx
    rw [fourth_norm]
    exact hs.bound 4 (by norm_num) _ hx
  intro s hs x hx
  exact ⟨((third_regular hs (outer_ne hx)).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero,
    (fifth_norm s x).le.trans (fifth_near hs hx le_rfl)⟩

theorem norm_of_fifth (hα : α ≤ 1) (hM : 0 ≤ M) {u : C4 n α}
    (hu : SphereBound 5 (realize4 n α u) M) : ‖u‖ ≤ 9*M := by
  apply (norm_comparison hα u).2 _ hM
  unfold SphereNormLE
  rw [restrict4_extend]
  exact (hu.lower (by norm_num : 4 ≤ 5)).bound

theorem compact_of_fifth (hα : α < 1) (hM : 0 ≤ M)
    (hA : ∀ u ∈ A, SphereBound 5 (realize4 n α u) M) :
    IsCompact (closure A) := by
  have hc := (compact_embed4 n hα).isCompact_closure_image_closedBall (9*M)
  have hk := hc.prod ((compact_three hM hA).prod (compact_four hM hA))
  apply ((inspect4 n α).isometry.isClosedEmbedding.isCompact_preimage hk).closure_of_subset
  intro u hu
  have hb := norm_of_fifth hα.le hM (hA _ hu)
  exact ⟨subset_closure ⟨u,mem_closedBall_zero_iff.mpr hb,rfl⟩,
    subset_closure (mem_image_of_mem (orderThree n α) hu),
    subset_closure (mem_image_of_mem (orderFour n α) hu)⟩

end PrescribedLp.Spherical
