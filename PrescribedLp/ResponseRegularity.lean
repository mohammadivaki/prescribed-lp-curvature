import PrescribedLp.ResponseCovariance
import PrescribedLp.LinearRegularity

/-! # Classical derivatives of the solution of the linearized equation -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 1250000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}


theorem Solves.response_regular (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) (hm : Matches d v g)
    (hv : ClassOn m β v) (hg : ClassOn m β g) (hb : ClassOn m β b)
    (hz : ∀ p : RoundSphere n, ζ p = b p) :
    ClassOn (m+2) ((β:ℝ)-α) (lift (response k q d ζ)) := by
  have hl := hαβ.trans_le hβ
  have hd := hm.moved_one hl.le hαβ hβ hv hg
  have hp := pull_near hl.le hαβ (holder_zero_of_higher hβ hb)
  have he : pull hl.le b 1 = ζ := by
    ext p
    exact (hp.self_of_nhds p).trans (hz p).symm
  have ha := moved_holder hl.le hαβ hβ hv hg
  have hc := ha.prod (pull_holder hl.le hαβ hβ hb)
  have hδ : 0 < (β:ℝ)-α := sub_pos.mpr (NNReal.coe_lt_coe.mpr hαβ)
  have hδ' : (β:ℝ)-α ≤ 1 := (sub_le_self _ α.2).trans (NNReal.coe_le_coe.mpr hβ)
  have hle : (m:WithTop ℕ∞) + 1 ≤ ∞ := by
    exact_mod_cast (show (m:ℕ∞)+1 ≤ ⊤ from le_top)
  let F (R : Endom n) := response k q (moved hl.le v g R) (pull hl.le b R)
  have hr : HolderRegularAt m ((β:ℝ)-α) F 1 := by
    have hh := h.response_smooth hk0 hk hq hα hl ζ
    rw [← hd,← he] at hh
    exact HolderRegularAt.smooth_comp
      (u:=fun R => (moved hl.le v g R,pull hl.le b R)) (a:=(1:Endom n))
      (v:=Function.uncurry (response (n:=n) (α:=α) k q))
      hδ hδ' (hh.of_le hle) hc
  have hs := (h.implicit hk0 hk hq hα hl).2
  rw [← hd] at hs
  have hn := ha.cont.continuousAt.eventually hs
  have ht := moved_apply hl.le hαβ hβ hv hg
  intro x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hu := turn_smooth p
  have heq : turn p x = 1 := turn_self p
  rw [← heq] at hr hn ht hp
  have ho : HolderRegularAt m ((β:ℝ)-α) (F ∘ turn p) x :=
    hr.comp hδ hδ' (HolderRegularAt.of_contDiff hδ' (hu.of_le hle))
      (Or.inr (hu.of_le (by simp)))
  have hid : HolderRegularAt m ((β:ℝ)-α) (id : Ambient n → Ambient n) x :=
    HolderRegularAt.of_contDiff hδ' contDiffAt_id
  have hw := HolderRegularAt.smooth_comp (u:=fun y => (y,F (turn p y))) (a:=x) hδ hδ'
    ((reconstruct_smooth p (F (turn p x))).of_le hle) (hid.prod ho)
  apply raise_two (lift_reg _ (point_ne p))
  apply hw.congr
  filter_upwards [hu.continuousAt.eventually hn,hu.continuousAt.eventually ht,
    hu.continuousAt.eventually hp,eventually_ne_nhds (point_ne p)] with y hy hy' hy'' hyn
  exact response_hessian hk0 hk hq hα hl p hyn h hy hm hy' hz hy''

/-- The factor on the right of the differentiated equation is s^q / v. -/
def force (q : ℝ) (s v f : Ambient n → ℝ) (x : Ambient n) :=
  v x * f x / s x ^ q

theorem force_holder (q : ℝ) (hs : ClassOn 5 β s) (hv : ClassOn 3 β v)
    (hf : ClassOn 3 β f) (hβ : 0 < β) (hβ' : β ≤ 1) (hp : Positive s) :
    ClassOn 3 β (force q s v f) := by
  have hδ := NNReal.coe_pos.mpr hβ
  have hδ' : (β:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hβ'
  intro x hx
  have hc : ContDiffAt ℝ 4 (fun z : ℝ => (z ^ q)⁻¹) (s x) :=
    (contDiffAt_id.rpow_const_of_ne (hp _ hx).ne').inv (Real.rpow_pos_of_pos (hp _ hx) q).ne'
  have ht := HolderRegularAt.smooth_comp (m:=3) hδ hδ' hc
    ((hs.lower hβ' (by norm_num : 3 ≤ 5)) x hx)
  unfold force
  simpa only [div_eq_mul_inv,Function.comp_def] using
    holder_mul hδ hδ' (holder_mul hδ hδ' (hv _ hx) (hf _ hx)) ht

end PrescribedLp.Spherical
