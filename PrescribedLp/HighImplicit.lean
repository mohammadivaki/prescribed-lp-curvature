import PrescribedLp.InitialIndex

/-! # The implicit function theorem in C^{5,α} and C^{3,α} -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient
variable {n k : ℕ} {α : ℝ≥0} {q : ℝ}
  {v g s : Ambient n → ℝ}
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 1800

variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
variable {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}
  {R : (F.E × F.E) × E.E → F.E} {u : E.E} {d : F.E × F.E}

/-- For each solution the higher residual vanishes at the given data.
Its partial derivative in the support function is the operator on p. 10. -/
theorem HighSolves.residual (h : HighSolves E F k q d u)
    (hi : ∀ w, value (i w) = E.inc w) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) :
    ∃ R : (F.E × F.E) × E.E → F.E, ContDiffAt ℝ ∞ R (d,u) ∧
      ResidualAt E F k q i hα'.le R (d,u) ∧ R (d,u) = 0 ∧
      ((fderiv ℝ R (d,u)) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
  have hn := hk0.trans_le hk
  have hu := h.low E F hi hn hk hα'.le
  have ha := hu.admissible hn
  obtain ⟨R,hR,he⟩ := higher_residual E F hi hk q hα hα'.le (z:=(d,u)) ha
  have hm := matches_unpack (F.inc d.1,F.inc d.2)
  have hz : Spherical.residual k q hα'.le (lowInput E F i (d,u)) = 0 :=
    (ha.iff_zero hk hα'.le hm.shift hm.datum).mp hu.2
  refine ⟨R,hR,he,F.injective ?_,h.invertible E F hi hk0 hk hq hα hα' hR he⟩
  rw [he.self_of_nhds,hz,neg_zero,map_zero]

/-- On a neighborhood of the two C³ Hölder data, the auxiliary problem
has a smooth solution map with values in the C⁵ Hölder space. -/
theorem HighSolves.implicit (h : HighSolves E F k q d u)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q) (hα : 0 < α) (hα' : α < 1) :
    ∃ ψ : F.E × F.E → E.E, ContDiffAt ℝ ∞ ψ d ∧ ψ d = u ∧
      ∀ᶠ c in 𝓝 d, HighSolves E F k q c (ψ c) := by
  obtain ⟨i,hi⟩ := E.two_map (by decide) hα'.le
  have hn := hk0.trans_le hk
  have ha := (h.low E F hi hn hk hα'.le).admissible hn
  obtain ⟨R,hR,he,hz,hD⟩ := h.residual E F hi hk0 hk hq hα hα'
  have hnz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hR.implicitFunction hnz hD
  have hp : ψ d = u := hR.implicitFunction_apply_self hnz hD
  have hψ : ContDiffAt ℝ ∞ ψ d := hR.contDiffAt_implicitFunction hnz hD
  have hc : Tendsto (fun c => (c,ψ c)) (𝓝 d) (𝓝 (d,u)) := by
    rw [← hp]
    exact continuousAt_id.prodMk_nhds hψ.continuousAt
  have hA : ∀ᶠ c in 𝓝 d, Admissible ((F.inc c.1,F.inc c.2),i (ψ c)) :=
    hc.eventually ((lowInput E F i).continuous.continuousAt.eventually (ha.nearby hα))
  refine ⟨ψ,hψ,hp,?_⟩
  filter_upwards [hA,hc.eventually he,hR.eventually_apply_implicitFunction hnz hD]
    with c hAdm he' hzero
  apply high_of_low E F (i:=i) _ hi hn hk hα'.le
  have hm := matches_unpack (F.inc c.1,F.inc c.2)
  refine ⟨hAdm.data,(hAdm.iff_zero hk hα'.le hm.shift hm.datum).mpr ?_⟩
  have hzero' : R (c,ψ c) = 0 := hzero.trans hz
  change F.inc (R (c,ψ c)) = -Spherical.residual k q hα'.le (lowInput E F i (c,ψ c)) at he'
  rw [hzero',map_zero] at he'
  exact neg_eq_zero.mp he'.symm

end PrescribedLp.Spherical
