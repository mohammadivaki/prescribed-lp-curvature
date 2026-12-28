import PrescribedLp.HighPath

/-! # The linearized operator as a smooth path in the operator norm -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}

open scoped Manifold
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
  {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}
  {R : (F.E × F.E) × E.E → F.E}

theorem input_admissible (hi : ∀ w, value (i w) = E.inc w)
    (hn : 0 < n) (hk : k ≤ n) (hα' : α ≤ 1) (hv : Positive v) (hg : Positive g)
    (hm : Matches (F.inc z.1.1,F.inc z.1.2) v g) (he : Auxiliary k q v g (E.read z.2)) :
    Admissible (lowInput E F i z) :=
  (hm.solves (u:=i z.2) hn hk hα' hv hg he
    (fun p => E.match_lift (hi z.2).symm _ (point_ne p))).admissible hn

theorem ResidualAt.linearization (hi : ∀ w, value (i w) = E.inc w)
    (hk : k ≤ n) (hα : 0 < α) (hα' : α ≤ 1) (hr : Ray s)
    (hm : Matches (F.inc z.1.1,F.inc z.1.2) v g) (he : ∀ x, ‖x‖ = 1 → E.read z.2 x = s x)
    (ha : Admissible (lowInput E F i z))
    (hR : DifferentiableAt ℝ R z) (h : ResidualAt E F k q i hα' R z)
    (L : E.E →L[ℝ] F.E) (hL : ∀ w (p : RoundSphere n),
      F.read (L w) p = linearized k q v g s (E.read w) p) :
    L = fderiv ℝ R z ∘L ContinuousLinearMap.inr ℝ _ _ := by
  have he' (y : Ambient n) (hy : y ≠ 0) : lift (i z.2) y = s y := by
    rw [E.match_lift (hi _).symm _ hy]
    have hn := norm_pos_iff.mpr hy
    conv_lhs => rw [← point_mul hy,(E.ray (by decide) _).scale _ hn]
    conv_rhs => rw [← point_mul hy,hr.scale _ hn]
    exact he _ (norm_sphere_point _)
  have ha' : Admissible ((F.inc z.1.1,F.inc z.1.2),i z.2) := ha
  refine ContinuousLinearMap.ext fun w => F.injective (HolderSpace.ext ?_)
  intro p
  change F.inc (L w) p = F.inc (fderiv ℝ R z (0,w)) p
  rw [← F.read_apply,hL,h.partial E F hk ha hR]
  exact (ha'.negative_partial hk q hα hα' hm he' (E.match_lift (hi w).symm) p).symm

theorem operator_path (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : EK.Smooth 4 v) (hg' : EK.Smooth 4 g)
    (T : ℝ → E.E →L[ℝ] F.E)
    (hT : ∀ t ∈ Icc (0:ℝ) 1, ∃ s,
      Auxiliary k q (blend v t) (blend g t) s ∧ Ray s ∧ ClassOn 5 α s ∧
      ∀ w (p : RoundSphere n), F.read (T t w) p =
        linearized k q (blend v t) (blend g t) s (E.read w) p) :
    ContDiffOn ℝ ∞ T (Icc 0 1) := by
  obtain ⟨i,hi⟩ := E.two_map (by decide) hα'.le
  obtain ⟨V,hV,eV⟩ := model_path F hα hα'.le hv'
  obtain ⟨G,hG,eG⟩ := model_path F hα hα'.le hg'
  have hm (r : ℝ) : Matches (F.inc (V r),F.inc (G r)) (blend v r) (blend g r) :=
    ⟨fun p => (F.read_apply _ p).symm.trans (eV r _ (norm_sphere_point p)),
      fun p => (F.read_apply _ p).symm.trans (eG r _ (norm_sphere_point p))⟩
  intro t ht
  obtain ⟨s,he,_,hs,_⟩ := hT t ht
  obtain ⟨U,hU,haux⟩ := high_path_local E F hk0 hk hq hα hα' hv hg hv' hg' ht hs he
  let Z (r : ℝ) := ((V r,G r),U r)
  have hz : ContDiffAt ℝ ∞ Z t := (hV.prodMk hG).contDiffAt.prodMk hU
  have ha (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
      (h : Auxiliary k q (blend v r) (blend g r) (E.read (U r))) :
      Admissible (lowInput E F i (Z r)) :=
    input_admissible E F (z:=Z r) hi (hk0.trans_le hk) hk hα'.le
      (blend_pos hv hr) (blend_pos hg hr) (hm r) h
  obtain ⟨R,hR,heR⟩ := higher_residual E F hi hk q hα hα'.le (ha t ht haux.self_of_nhds)
  have hd : ∀ᶠ y in 𝓝 (Z t), DifferentiableAt ℝ R y :=
    ((hR.of_le (m:=1) (by simp)).eventually (by simp)).mono fun _ hy => hy.differentiableAt_one
  have hr : ∀ᶠ y in 𝓝 (Z t), ResidualAt E F k q i hα'.le R y :=
    eventually_eventually_nhds.mpr heR
  have hc : ContDiffAt ℝ ∞
      (fun r => fderiv ℝ R (Z r) ∘L (ContinuousLinearMap.inr ℝ (F.E × F.E) E.E)) t :=
    ((hR.fderiv_right (m:=∞) (by simp)).comp t hz).clm_comp contDiffAt_const
  refine hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds haux,
    mem_nhdsWithin_of_mem_nhds (hz.continuousAt.eventually (hd.and hr))] with r hr h₁ h₂
  obtain ⟨w,hw,hw',_,hL⟩ := hT r hr
  have he' := h₁.unique hw hk (zero_lt_one.trans hq) (blend_pos hv hr) (blend_pos hg hr)
  exact h₂.2.linearization E F hi hk hα hα'.le hw' (hm r) he' (ha r hr h₁) h₂.1 _ hL

end PrescribedLp.Spherical
