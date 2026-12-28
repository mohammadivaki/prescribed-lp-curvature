import TauCeti.Analysis.Holder.Postcomposition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth composition on a Hölder space over a compact domain

Only the values in a neighborhood of the image enter the proof.
-/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Spherical

variable {α : ℝ≥0} {X Y Z : Type} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Classical in
def compose (G : Y → Z) (f : HolderSpace α X Y) : HolderSpace α X Z :=
  if h : ∃ g : HolderSpace α X Z, ∀ x, g x = G (f x) then h.choose else 0

omit [CompactSpace X] [FiniteDimensional ℝ Y] in
theorem compose_of_eq (G : Y → Z) (f : HolderSpace α X Y) (g : HolderSpace α X Z)
    (h : ∀ x, g x = G (f x)) : compose G f = g := by
  have he : ∃ g : HolderSpace α X Z, ∀ x, g x = G (f x) := ⟨g,h⟩
  rw [compose,dite_eq_left he]
  ext x
  exact (he.choose_spec x).trans (h x).symm

def SmoothNear (G : Y → Z) (y : Y) := ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ G z

theorem smooth_cutoff {K : Set Y} (hK : IsCompact K) {G : Y → Z}
    (hG : ∀ y ∈ K, SmoothNear G y) :
    ∃ (F : Y → Z) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      EqOn F G (thickening δ K) := by
  let U := interior {y | ContDiffAt ℝ ∞ G y}
  have hsub : K ⊆ U := fun y hy => mem_interior_iff_mem_nhds.mpr (hG y hy)
  obtain ⟨δ,hδ,hi⟩ := hK.exists_cthickening_subset_open isOpen_interior hsub
  obtain ⟨φ,hφ,_,hs,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  let F (y : Y) := φ y • G y
  have hz (y : Y) (hy : y ∉ cthickening δ K) : F y = 0 := by
    have hh : φ y = 0 := by
      by_contra hn
      exact hy (thickening_subset_cthickening _ _ (by rw [← hs]; exact hn))
    simp [F,hh]
  refine ⟨F,δ/2,half_pos hδ,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ cthickening δ K
    · exact hφ.contDiffAt.smul (show ContDiffAt ℝ ∞ G y from interior_subset (hi hy))
    · exact (contDiffAt_const (c:=(0:Z))).congr_of_eventuallyEq
        ((isClosed_cthickening.isOpen_compl.eventually_mem hy).mono fun z h => hz z h)
  · apply (hK.cthickening (r:=δ)).of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun y hy => Classical.byContradiction fun h => hy (hz y h)) isClosed_cthickening
  · intro y hy
    simp [F,(h₁ y).mp (thickening_subset_cthickening _ _ hy)]

variable {G : Y → Z} {f : HolderSpace α X Y}

theorem compose_local (h : ∀ x, SmoothNear G (f x)) :
    ContDiffAt ℝ ∞ (compose (α:=α) (X:=X) G) f ∧ ∀ x, compose G f x = G (f x) := by
  obtain ⟨F,δ,hδ,hd,hc,he⟩ := smooth_cutoff (isCompact_range f.continuous)
    (G:=G) (by rintro _ ⟨x,rfl⟩; exact h x)
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  have hl : LipschitzWith C.toNNReal F :=
    lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable (by simp)) fun x =>
      NNReal.coe_le_coe.mp ((hC x).trans (Real.le_coe_toNNReal _))
  have hd' := HolderSpace.contDiff_infty_compLeft (α:=α) (X:=X) hl hd fun i _ =>
    (hc.iteratedFDeriv (𝕜:=ℝ) i).exists_bound_of_continuous
      (hd.continuous_iteratedFDeriv (by exact_mod_cast (show (i:ℕ∞) ≤ ⊤ from le_top)))
  have heq : compose (α:=α) (X:=X) G =ᶠ[𝓝 f] HolderSpace.compLeft F hl := by
    filter_upwards [ball_mem_nhds f hδ] with g hg
    apply compose_of_eq
    intro x
    apply he
    refine mem_thickening_iff.mpr ⟨f x,mem_range_self x,?_⟩
    rw [dist_eq_norm]
    exact ((g-f).norm_apply_le x).trans_lt (by rwa [← dist_eq_norm])
  refine ⟨hd'.contDiffAt.congr_of_eventuallyEq heq, fun x => ?_⟩
  rw [heq.eq_of_nhds]
  exact he (mem_thickening_iff.mpr ⟨f x,mem_range_self x,by simpa using hδ⟩)

end PrescribedLp.Spherical
