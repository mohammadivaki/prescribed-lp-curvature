import PrescribedLp.HighSolves
import PrescribedLp.FredholmPerturbation

/-! # A comparison equation for each admissible support function -/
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

theorem admissible_reference (hi : ∀ w, value (i w) = E.inc w)
    (hk : k ≤ n) (hα : 0 < α) (hα' : α ≤ 1) (h : Admissible (lowInput E F i z)) :
    ∃ f, Positive f ∧ ClassOn 3 α f ∧
      Auxiliary k 1 (F.read z.1.1) f (E.read z.2) := by
  let V := F.read z.1.1
  let S := E.read z.2
  let A (x : Ambient n) := speedAt k (highBlock E F z x)
  let a (x : Ambient n) := A x * V x / S x
  have ha := (lowInput E F i).continuous.continuousAt.eventually (h.nearby hα)
  have hc : ∀ᶠ y in 𝓝 z, ∀ p : RoundSphere n, SmoothNear (speedAt k) (highBlock E F y p) := by
    filter_upwards [ha] with y hy p
    rw [highBlock_apply E F hi hα']
    exact hy.speed_smooth hk hα' p
  have hd : ClassOn 3 α A :=
    ((highBlock_varies E F hα hα' z).after hα hα' hc).regular.self_of_nhds
  have hv : Positive V := by
    intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change 0 < F.read z.1.1 p
    rw [F.read_apply]
    exact (h.data p).1
  have hs : Positive S := by
    intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change 0 < E.read z.2 p
    rw [E.read_apply,← hi]
    exact h.support p
  have he (p : RoundSphere n) : ∃ r : Fin n → ℝ,
      HasRadii p (radiiForm S V p) r ∧ (∀ j, 0 < r j) ∧ A p = speed k r := by
    obtain ⟨r,e,hp⟩ := principal_exists (i z.2) p (F.inc z.1.1 p)
    have hpos := h.eigen_pos hp
    have hu := hp.radii (a:=(F.inc z.1.1,F.inc z.1.2)) (v:=V) (fun y => (F.read_apply _ y).symm)
    refine ⟨r,hu.congr ?_,hpos,?_⟩
    · intro v hv' horth
      have hh : lift (i z.2) ∘ ChouWang.arc p v = S ∘ ChouWang.arc p v := by
        funext t
        exact E.match_lift (hi _).symm _ (norm_ne_zero_iff.mp
          ((ChouWang.norm_arc (norm_sphere_point p) hv' horth t).trans_ne one_ne_zero))
      rw [radiiForm,radiiForm,hh]
    · rw [show A p = _ from congrArg (speedAt k) (highBlock_apply E F hi hα' z p),blocks_apply]
      exact hp.speed_eq hk hpos
  have hp : Positive a := by
    intro x hx
    obtain ⟨r,_,hr,he'⟩ := he ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change A x = speed k r at he'
    exact div_pos (mul_pos (he'.symm ▸ speed_pos hk hr) (hv _ hx)) (hs _ hx)
  have hb : ClassOn 3 α a := by
    intro x hx
    have hδ := NNReal.coe_pos.mpr hα
    have hδ' := NNReal.coe_le_coe.mpr hα'
    exact HolderRegularAt.smooth_comp (v:=fun y : ℝ × ℝ => y.1 / y.2) hδ hδ'
      (contDiffAt_fst.div contDiffAt_snd (hs x hx).ne')
      ((holder_mul hδ hδ' (hd x hx) (F.regular z.1.1 x hx)).prod
        (((E.regular z.2).lower hα' (by decide : 3 ≤ 5)) x hx))
  refine ⟨a,hp,hb,regular_of_contDiffAt (fun x hx =>
    (E.regular z.2 x hx).cont.of_le (by norm_num)),hs,fun x hx => ?_⟩
  obtain ⟨r,hr,hpos,hA⟩ := he ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  refine ⟨r,hr,hpos,?_⟩
  change A x = speed k r at hA
  change speed k r = S x ^ (1:ℝ) * (A x * V x / S x) / V x
  rw [← hA,Real.rpow_one,mul_div_cancel₀ _ (hs _ hx).ne',mul_div_cancel_right₀ _ (hv _ hx).ne']

end PrescribedLp.Spherical
