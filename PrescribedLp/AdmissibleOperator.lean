import PrescribedLp.AdmissibleReference

/-! # Smooth families of Fredholm operators at admissible triples -/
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

abbrev HighInput := (F.E × F.E) × E.E

def LinearizesAt (k : ℕ) (q : ℝ) (z : HighInput E F) (L : E.E →L[ℝ] F.E) :=
  Linearizes E F k q (F.read z.1.1) (F.read z.1.2) (E.read z.2) L

theorem ResidualAt.linearizes (hi : ∀ w, value (i w) = E.inc w)
    (hk : k ≤ n) (hα : 0 < α) (hα' : α ≤ 1) (ha : Admissible (lowInput E F i z))
    (hR : DifferentiableAt ℝ R z) (h : ResidualAt E F k q i hα' R z) :
    LinearizesAt E F k q z (fderiv ℝ R z ∘L ContinuousLinearMap.inr ℝ _ _) := by
  intro w p
  have ha' : Admissible ((F.inc z.1.1,F.inc z.1.2),i z.2) := ha
  change F.read (fderiv ℝ R z (0,w)) p = _
  rw [F.read_apply,h.partial E F hk ha hR]
  exact ha'.negative_partial hk q hα hα' (high_matches F z.1)
    (E.match_lift (hi _).symm) (E.match_lift (hi _).symm) p

theorem admissible_fredholm (hi : ∀ w, value (i w) = E.inc w)
    (hk0 : 0 < k) (hk : k ≤ n) (hα : 0 < α) (hα' : α < 1)
    (ha : Admissible (lowInput E F i z)) {L : E.E →L[ℝ] F.E}
    (hL : LinearizesAt E F k q z L) : L.IsFredholm := by
  obtain ⟨f,hf,hf',he⟩ := admissible_reference E F hi hk hα hα'.le ha
  have hp := ha.data.positive (high_matches F z.1)
  exact Linearizes.fredholm E F hL hk0 hk hα hα' hp.1 hf (F.regular _) (F.regular _)
    hf' (E.regular _) (E.ray (by decide) _) he

theorem operator_on_path (hi : ∀ w, value (i w) = E.inc w)
    (hk0 : 0 < k) (hk : k ≤ n) (q : ℝ) (hα : 0 < α) (hα' : α < 1)
    {Z : ℝ → HighInput E F} (hZ : ContDiff ℝ ∞ Z)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, Admissible (lowInput E F i (Z t))) :
    ∃ T : ℝ → E.E →L[ℝ] F.E, ContDiffOn ℝ ∞ T (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, LinearizesAt E F k q (Z t) (T t) ∧ (T t).IsFredholm := by
  have h (t) (ht : t ∈ Icc (0:ℝ) 1) : ∃ L, LinearizesAt E F k q (Z t) L := by
    obtain ⟨R,hR,he⟩ := higher_residual E F hi hk q hα hα'.le (ha _ ht)
    exact ⟨_,he.linearizes E F hi hk hα hα'.le (ha _ ht) (hR.differentiableAt (by simp))⟩
  choose! T hT using h
  refine ⟨T,?_,fun t ht => ⟨hT t ht,
    admissible_fredholm E F hi hk0 hk hα hα' (ha t ht) (hT t ht)⟩⟩
  intro t ht
  obtain ⟨R,hR,heR⟩ := higher_residual E F hi hk q hα hα'.le (ha t ht)
  have hd : ∀ᶠ y in 𝓝 (Z t), DifferentiableAt ℝ R y :=
    ((hR.of_le (m:=1) (by simp)).eventually (by simp)).mono fun _ hy => hy.differentiableAt_one
  have hr : ∀ᶠ y in 𝓝 (Z t), ResidualAt E F k q i hα'.le R y :=
    eventually_eventually_nhds.mpr heR
  have hc : ContDiffAt ℝ ∞
      (fun r => fderiv ℝ R (Z r) ∘L (ContinuousLinearMap.inr ℝ (F.E × F.E) E.E)) t :=
    ((hR.fderiv_right (m:=∞) (by simp)).comp t hZ.contDiffAt).clm_comp contDiffAt_const
  refine hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hZ.continuous.continuousAt.eventually (hd.and hr))] with r hr h₂
  exact Linearizes.unique E F (hT r hr) (h₂.2.linearizes E F hi hk hα hα'.le (ha r hr) h₂.1)

end PrescribedLp.Spherical
