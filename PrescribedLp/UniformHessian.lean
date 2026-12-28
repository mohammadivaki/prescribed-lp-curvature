import PrescribedLp.UniformOrbit

/-! # The uniform Hölder estimate for the Hessians -/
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

theorem Family.hessian (h : Family k q V G S) (hv : ClassOn m 1 V) (hg : ClassOn m 1 G)
    (hδ : 0 < δ) (hδ' : δ < 1) (p : RoundSphere n) :
    ∃ H : Ambient n → Seq (Hess n), HolderRegularAt m δ H p.val ∧
      ∀ᶠ x in 𝓝 p.val, ∀ j, fderiv ℝ (fderiv ℝ (S j)) x = H x (idx j) := by
  let β : ℝ≥0 := ⟨1-δ,sub_nonneg.mpr hδ'.le⟩
  have hb : 0 < β := NNReal.coe_pos.mp (sub_pos.mpr hδ')
  have hb' : β < 1 := NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; exact sub_lt_self _ hδ)
  obtain ⟨α,hα,hab⟩ := exists_between hb
  obtain ⟨hr,he⟩ := h.rotation hα hab hb' hv hg
  rw [show 1-(β:ℝ) = δ by change 1-(1-δ) = δ; ring,← turn_self p] at hr
  rw [← turn_self p] at he
  let O := rotateSolutions k q hab hb' V G
  let L : Ambient n →L[ℝ] Seq (Ambient n) := ContinuousLinearMap.const ℝ K
  let Z (x : Ambient n) := pairL _ _ (L x,O (turn p x))
  have hl : (m:WithTop ℕ∞) + 1 ≤ ∞ := by
    exact_mod_cast (show (m:ℕ∞)+1 ≤ ⊤ from le_top)
  have ht := turn_smooth p
  have ho : HolderRegularAt m δ (O ∘ turn p) p.val :=
    hr.comp hδ hδ'.le (HolderRegularAt.of_contDiff hδ'.le (ht.of_le hl))
      (Or.inr (ht.of_le (by simp)))
  have hL : HolderRegularAt m δ L p.val := HolderRegularAt.of_contDiff hδ'.le L.contDiff.contDiffAt
  have hz : HolderRegularAt m δ Z p.val :=
    HolderRegularAt.smooth_comp hδ hδ'.le
      ((pairL (Ambient n) (C2 n α)).contDiff.contDiffAt (n:=(m:WithTop ℕ∞)+1)) (hL.prod ho)
  have hc : ∀ t, ContDiffAt ℝ (↑(m+1:ℕ)) (Spherical.reconstruct p) (Z p t) :=
    fun t => (reconstruct_smooth p (O (turn p p) t)).of_le (by simp)
  obtain ⟨hd,hnear⟩ := apply_smooth hc
  rw [Nat.cast_add,Nat.cast_one] at hd
  refine ⟨apply (Spherical.reconstruct p) ∘ Z,HolderRegularAt.smooth_comp hδ hδ'.le hd hz,?_⟩
  filter_upwards [ht.continuousAt.eventually he,hz.cont.continuousAt.eventually hnear,
    eventually_ne_nhds (point_ne p)] with x he' hx hn j
  rw [Function.comp_apply,hx]
  exact h.rotated_second (hab.trans hb').le p j hn (he' (idx j))

end PrescribedLp.Uniform
