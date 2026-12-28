import PrescribedLp.Recover
import PrescribedLp.RadialHolder

/-! # Higher regularity for the auxiliary equation

For each rotation the solution is uniquely determined by the rotated
data. Differentiating this identity and evaluating the Hessian at a fixed
normal recovers two derivatives in addition to the parameter derivatives.
-/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {a : Pair n α} {q : ℝ} {u w : C2 n α} {v g : Ambient n → ℝ}


theorem raise_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Y} {x : E} {δ : ℝ} (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ F z)
    (hh : HolderRegularAt m δ (fderiv ℝ F) x) :
    HolderRegularAt (m+1) δ F x := by
  apply HolderRegularAt.of_deriv _ hh
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hd,fun _ hz => hz.hasFDerivAt⟩,hh.cont⟩

theorem raise_two {F : Ambient n → ℝ} {x : Ambient n} {δ : ℝ} (hc : ContDiffAt ℝ 2 F x)
    (hh : HolderRegularAt m δ (fderiv ℝ (fderiv ℝ F)) x) :
    HolderRegularAt (m+2) δ F x := by
  have he := hc.eventually (by simp)
  exact raise_order (he.mono fun _ hz => hz.differentiableAt two_ne_zero)
    (raise_order (he.mono fun _ hz =>
      (hz.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero) hh)

theorem lift_class (hα : α ≤ 1) (u : C2 n α) : ClassOn 2 α (lift u) := by
  intro x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hr := lift_reg u (point_ne p)
  apply raise_two (m:=0) hr
  have hb := rhs_holder hα (hessian u) (ball_outer p)
  refine ⟨(hr.fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) le_rfl,
    _,NNReal.coe_nonneg (32 * ‖hessian u‖₊),_,ball_mem_nhds p.val (by norm_num : (0:ℝ) < 2*(1/4)),?_⟩
  intro z hz y hy
  rw [dist_zero_jet,second u (outer_ne (ball_outer p hz)),second u (outer_ne (ball_outer p hy))]
  exact hb.dist_le hz hy

theorem Solves.regularity (h : Solves k q a u) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) (ha : Matches a v g)
    (hv : ClassOn m β v) (hg : ClassOn m β g) :
    ClassOn (m+2) ((β:ℝ)-α) (lift u) := by
  obtain ⟨hr,he⟩ := h.orbit_holder hk0 hk hq hα hαβ hβ ha hv hg
  have hl := hαβ.le.trans hβ
  have hs := h.auxiliary (hk0.trans_le hk) hk hl ha
  obtain ⟨hv',hg'⟩ := h.1.positive ha
  have hp : 0 < (β:ℝ)-α := sub_pos.mpr (NNReal.coe_lt_coe.mpr hαβ)
  have hp' : (β:ℝ)-α ≤ 1 := (sub_le_self _ α.2).trans (NNReal.coe_le_coe.mpr hβ)
  intro x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have ht := turn_smooth p
  have heq : turn p x = 1 := turn_self p
  rw [← heq] at hr he
  let O := orbit k q hl v g
  have hle : (m:WithTop ℕ∞) + 1 ≤ ∞ := by
    exact_mod_cast (show (m:ℕ∞)+1 ≤ ⊤ from le_top)
  have ho : HolderRegularAt m ((β:ℝ)-α) (O ∘ turn p) x :=
    hr.comp hp hp' (HolderRegularAt.of_contDiff hp' (ht.of_le hle))
      (Or.inr (ht.of_le (by simp)))
  have hid : HolderRegularAt m ((β:ℝ)-α) (id : Ambient n → Ambient n) x :=
    HolderRegularAt.of_contDiff hp' contDiffAt_id
  have hw := HolderRegularAt.smooth_comp (u:=fun y => (y,O (turn p y))) (a:=x) hp hp'
    ((reconstruct_smooth p (O (turn p x))).of_le hle) (hid.prod ho)
  apply raise_two (lift_reg u (point_ne p))
  apply hw.congr
  filter_upwards [ht.continuousAt.eventually he,eventually_ne_nhds (point_ne p)] with y hy hyn
  exact recover_hessian hs hv' hg' hk hq p hyn hy

end PrescribedLp.Spherical
