import PrescribedLp.LinearizedRange
import PrescribedLp.LinearizedInverse
import PrescribedLp.ClosedGraph

/-! # The isomorphism in the proof of Theorem 3.3 -/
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

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)

theorem Admissible.negative_partial (ha : Admissible (d,U)) (hk : k ≤ n)
    (q : ℝ) (hα : 0 < α) (hα' : α ≤ 1) (hm : Matches d v g)
    (hU : ∀ x, x ≠ 0 → lift U x = s x) (hW : ∀ x, x ≠ 0 → lift W x = u x)
    (p : RoundSphere n) : (-partialSupport k q hα' (d,U)) W p = linearized k q v g s u p := by
  change -(partialSupport k q hα' (d,U) W p) = _
  rw [ha.linearized_eq hk q hα hα' hm,neg_neg,representation_linearized hU hW]

/-- At each solution of (3.2) the linearization is an isomorphism from
C^{5,α} onto C^{3,α}. In particular, it is Fredholm of index zero. -/
theorem linearized_equivalence (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 3 α v) (hg' : ClassOn 3 α g) (hs : ClassOn 5 α s)
    (hr : Ray s) (h : Auxiliary k q v g s) :
    ∃ L : E.E ≃L[ℝ] F.E, ∀ z (p : RoundSphere n),
      F.read (L z) p = linearized k q v g s (E.read z) p := by
  obtain ⟨U,hU⟩ := hr.exists_lift_smooth hα'.le (fun _ hx => (hs _ hx).cont.of_le (by norm_num))
  obtain ⟨d,hd⟩ := hv'.matches (m:=2) hg' hα'.le
  have hn := hk0.trans_le hk
  have hu := hd.solves (u:=U) hn hk hα'.le hv hg h (fun p => hU _ (point_ne p))
  have hs' := hs.of_same_ray hr (lift_ray U) fun p => (hU _ (point_ne p)).symm
  have ha := hu.admissible hn
  let T := -partialSupport k q hα'.le (d,U)
  have hi : Function.Injective T := by
    intro w z he
    exact (ha.elliptic hk0 hk hq hα hα'.le).injective (neg_injective he)
  have h₁ (x : E.E) : ∃ y W, E.inc x = value W ∧ F.inc y = T W := by
    obtain ⟨W,hw,hw'⟩ := E.exists_two (by decide) hα'.le x
    have hc := ha.maps_higher hk0 hk hq hα hα'.le hd hv' hg' hs' hw'
    obtain ⟨z,hz⟩ := (F.range_iff _).mpr hc
    exact ⟨z,W,hw,hz⟩
  have h₂ (y : F.E) : ∃ x W, E.inc x = value W ∧ F.inc y = T W := by
    obtain ⟨w,hrw,hw,he,-⟩ :=
      linearized_invertible hk0 hk hq hα hα' hv hg hv' hg' hs hr h (F.regular y)
    obtain ⟨W,hW⟩ := hrw.exists_lift_smooth hα'.le fun _ hx => (hw _ hx).cont.of_le (by norm_num)
    obtain ⟨x,hx⟩ := E.realize hα hα'.le hw
    refine ⟨x,W,HolderSpace.ext ?_,HolderSpace.ext ?_⟩
    · intro p
      rw [hx,← lift_coe,hW _ (point_ne p)]
    · intro p
      exact ((ha.negative_partial hk q hα hα'.le hd hU hW p).trans
        ((he p).trans (F.read_apply _ _))).symm
  obtain ⟨L,hL⟩ := graph_equivalence E.inc F.inc value T
    E.injective F.injective value_inj hi h₁ h₂
  refine ⟨L,fun z p => ?_⟩
  obtain ⟨W,hw,he⟩ := hL z
  rw [F.read_apply,he]
  exact ha.negative_partial hk q hα hα'.le hd hU (E.match_lift hw) p

end PrescribedLp.Spherical
