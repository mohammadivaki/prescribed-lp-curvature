import PrescribedLp.UniformAuxiliary
import PrescribedLp.ClassicalEstimates
import PrescribedLp.UniformExtraction
import PrescribedLp.FixedEquation

/-! # The uniform estimates for (2.1) -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}
open EK Trace
open scoped RealInnerProductSpace
variable {f s : Ambient n → ℝ} {a b A : ℝ} {r : ℕ}
variable {F : ℕ → Ambient n → ℝ} {p : ℝ} {ℓ : ℕ}

theorem prescribed_family (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpk : p < k + 1)
    (ha : 0 < a) (hM : 0 < M) (hf : ∀ j, Datum 2 (F j) a M)
    (hr : ∀ j, Ray (S j))
    (hs : ∀ j, Prescribed k p (F j) (S j)) :
    Family k (exponent k p) (bundle S) (bundle (roots k F)) S := by
  obtain ⟨A,hA,hest⟩ := classical_estimates hk0 hk hp hpk ha (by positivity : 0 < 2*M)
  have hd (j) : Smooth 3 (S j) := (hest _ _ (hf j).field (hr j) (hs j)).1
  have he (j) : Estimates (S j) A := (hest _ _ (hf j).field (hr j) (hs j)).2
  obtain ⟨B,hB,hb⟩ := radial_bound n hA
  have hS (j) : SphereBound 2 (S j) B :=
    hb _ (hr j) (field_solution hA (he j) (hd j)).toBounds
  obtain ⟨D,hD,hg⟩ := Datum.root hk ha hM hf
  have hG (j) : SphereBound 2 (roots k F j) D := (hg j).toSphereBound
  refine ⟨hk0,hk,(exponent_bounds hk0 hp hpk).1,
    SphereBound.family_class hS,SphereBound.family_class hG,
    hd,hr,?_,?_,?_⟩
  · intro j
    have hu := (prescribed_iff_auxiliary hk0.ne' hk ((hf j).positive ha) (hs j).2.2.1).mp (hs j)
    exact hu.change_data (on_sphere hS j) (on_sphere hG j)
  · refine ⟨min (1/A) (root n k a),max (2*B) (2*D),A,
      lt_min (one_div_pos.mpr hA) (root_pos hk ha),lt_of_lt_of_le (by positivity) (le_max_left _ _),
      hA,fun j => ?_⟩
    have hV := SphereBound.component_field hS (a:=1/A) (fun i x hx => (he i x hx).1) j
    have hG' := Datum.component (F:=roots k F) hg j
    exact ⟨hV.enlarge (min_le_left _ _) (le_max_left _ _),
      hG'.enlarge (min_le_right _ _) (le_max_right _ _),
      shift_estimates ((he j).auxiliary ((hd j).lower (by norm_num))) (on_sphere hS j)⟩
  intro φ v g _ hv' hg'
  exact auxiliary_limit_C2 hk0 hk (exponent_bounds hk0 hp hpk).1
    (lt_min (one_div_pos.mpr hA) (root_pos hk ha))
    (lt_of_lt_of_le (by positivity : 0 < 2*B) (le_max_left _ (2*D)))
    (fun j => (SphereBound.component_field hS (a:=1/A)
      (fun i x hx => (he i x hx).1) (φ j)).enlarge (min_le_left _ _) (le_max_left _ _))
    (fun j => (Datum.component (F:=roots k F) hg (φ j)).enlarge
      (min_le_right _ _) (le_max_right _ _)) hv' hg'

theorem Family.fixed_regular (h : Family k q (bundle S) G S) (hm : 1 ≤ m)
    (hg : ClassOn m 1 G) : ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn (m+2) δ (bundle S) := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro δ hδ hδ'
    by_cases hz : m = 0
    · subst m
      exact h.regular h.shift hg hδ hδ'
    have hG : ClassOn m 1 G := ClassOn.of_smooth le_rfl fun x hx => (hg x hx).cont
    have hc := ih (by omega) hG (1/2) (by norm_num) (by norm_num)
    have hS : ClassOn (m+1) 1 (bundle S) :=
      ClassOn.of_smooth le_rfl fun x hx => (hc x hx).cont
    exact h.regular hS hg hδ hδ'

end PrescribedLp.Uniform
