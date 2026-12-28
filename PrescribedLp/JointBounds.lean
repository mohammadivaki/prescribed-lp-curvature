import PrescribedLp.UniformSection
import PrescribedLp.UniformRoot

/-! # Uniform bounds for families on the sphere -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open scoped Manifold
open PrescribedLp.Uniform

set_option maxHeartbeats 650000

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem partial_norm_continuous {F : Z × E → Y} {z : Z} {x : E}
    (h : ContDiffAt ℝ m F (z,x)) :
    ContinuousAt (fun a : Z × E => ‖iteratedFDeriv ℝ m (fun y => F (a.1,y)) a.2‖) (z,x) := by
  induction m generalizing Y with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact h.continuousAt.norm
  | succ m ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    have hg : ContDiffAt ℝ (m+1) F (z,x) := by simpa only [Nat.cast_succ] using h
    exact ih (Y:=E →L[ℝ] Y) (F:=dRight F) (dRight_regular (m:=m) hg)

theorem uniform_partials {F : Z × E → Y} {K : Set (Z × E)} (hc : IsCompact K)
    (hd : ∀ a ∈ K, ContDiffAt ℝ m F a) :
    ∃ B, 0 < B ∧ ∀ a ∈ K, ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => F (a.1,y)) a.2‖ ≤ B := by
  have hb (i : Fin (m+1)) :
      ∃ B, ∀ a ∈ K, ‖iteratedFDeriv ℝ i.val (fun y => F (a.1,y)) a.2‖ ≤ B := by
    let G (a : Z × E) := ‖iteratedFDeriv ℝ i.val (fun y => F (a.1,y)) a.2‖
    have hg : ContinuousOn G K := by
      intro a ha
      exact (partial_norm_continuous (m:=i.val) (F:=F) (z:=a.1) (x:=a.2)
        ((hd _ ha).of_le (by exact_mod_cast (show i.val ≤ m by omega)))).continuousWithinAt
    obtain ⟨B,hB⟩ := hc.bddAbove_image hg
    exact ⟨B,fun a ha => hB (mem_image_of_mem G ha)⟩
  choose B hB using hb
  obtain ⟨L,hL⟩ := (finite_range B).bddAbove
  exact ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),fun a ha i hi =>
    (hB ⟨i,by omega⟩ a ha).trans ((hL (mem_range_self _)).trans (le_max_right _ _))⟩

theorem path_norm {F : ℝ → Ambient n → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = 1 → ContDiffAt ℝ m (Function.uncurry F) (t,x)) :
    ∃ B, 0 < B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ i ≤ m, ∀ x, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ i (F t) x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := uniform_partials (F:=Function.uncurry F)
    (isCompact_Icc.prod (isCompact_sphere _ _)) (m:=m)
    (fun z hz => hd _ hz.1 _ (mem_sphere_zero_iff_norm.mp hz.2))
  exact ⟨B,hB,fun t ht i hi x hx => h (t,x) ⟨ht,mem_sphere_zero_iff_norm.mpr hx⟩ i hi⟩

end PrescribedLp.Spherical
