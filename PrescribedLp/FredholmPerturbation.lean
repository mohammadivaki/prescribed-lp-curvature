import PrescribedLp.CompactZeroth
import PrescribedLp.LinearizedEquivalence
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-! # The Fredholm property of the operator on pages 10–11

Compare with an auxiliary equation of exponent one at the same support
function and shift. Only the zeroth order term of the linearization changes.
-/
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
variable {L : E.E →L[ℝ] F.E}

def Linearizes (k : ℕ) (q : ℝ) (v g s : Ambient n → ℝ) (L : E.E →L[ℝ] F.E) :=
  ∀ w (p : RoundSphere n), F.read (L w) p = linearized k q v g s (E.read w) p

theorem Linearizes.unique {T : E.E →L[ℝ] F.E} (h : Linearizes E F k q v g s L)
    (ht : Linearizes E F k q v g s T) : L = T := by
  refine ContinuousLinearMap.ext fun w => F.injective (HolderSpace.ext ?_)
  intro p
  rw [← F.read_apply,← F.read_apply,h w p,ht w p]

theorem Linearizes.injective (hL : Linearizes E F k q v g s L)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α ≤ 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 3 α v) (hg' : ClassOn 3 α g) (hs : ClassOn 5 α s)
    (hr : Ray s) (h : Auxiliary k q v g s) : Function.Injective L := by
  obtain ⟨U,hU⟩ := hr.exists_lift_smooth hα' fun _ hx => (hs _ hx).cont.of_le (by norm_num)
  obtain ⟨d,hd⟩ := hv'.matches (m:=2) hg' hα'
  obtain ⟨i,hi⟩ := E.two_map (by decide) hα'
  have hn := hk0.trans_le hk
  have ha := (hd.solves (u:=U) hn hk hα' hv hg h (fun p => hU _ (point_ne p))).admissible hn
  intro u w he
  have he' : -partialSupport k q hα' (d,U) (i u) = -partialSupport k q hα' (d,U) (i w) := by
    apply HolderSpace.ext
    intro p
    have hu := ha.negative_partial hk q hα hα' hd hU (E.match_lift (hi u).symm) p
    have hw := ha.negative_partial hk q hα hα' hd hU (E.match_lift (hi w).symm) p
    rw [← hL,he,hL] at hu
    exact hu.trans hw.symm
  have he'' := (ha.elliptic hk0 hk hq hα hα').injective (neg_injective he')
  exact E.injective (by rw [← hi,← hi,he''])

theorem Linearizes.fredholm (hL : Linearizes E F k q v g s L)
    (hk0 : 0 < k) (hk : k ≤ n) (hα : 0 < α) (hα' : α < 1)
    (hv : Positive v) (hf : Positive f) (hv' : ClassOn 3 α v)
    (hg' : ClassOn 3 α g) (hf' : ClassOn 3 α f) (hs : ClassOn 5 α s) (hr : Ray s)
    (h : Auxiliary k 1 v f s) : L.IsFredholm := by
  let a (y : Ambient n) := s y ^ (q-1) * g y
  let b (y : Ambient n) := f y / v y - q * (a y / v y)
  have hδ := NNReal.coe_pos.mpr hα
  have hδ' := NNReal.coe_le_coe.mpr hα'.le
  have hd : ClassOn 3 α a := by
    intro x hx
    apply holder_mul hδ hδ' _ (hg' _ hx)
    exact HolderRegularAt.smooth_comp (v:=fun t : ℝ => t ^ (q-1)) hδ hδ'
      (contDiffAt_id.rpow_const_of_ne (h.2.1 x hx).ne') ((hs.lower hα'.le (by decide : 3 ≤ 5)) x hx)
  have hb : ClassOn 3 α b := fun x hx =>
    holder_sub hδ hδ'
      (HolderRegularAt.smooth_comp (v:=fun z : ℝ × ℝ => z.1 / z.2) hδ hδ'
        (contDiffAt_fst.div contDiffAt_snd (hv x hx).ne') ((hf' x hx).prod (hv' x hx)))
      (HolderRegularAt.smooth_comp (v:=fun z : ℝ × ℝ => q * (z.1 / z.2)) hδ hδ'
        (contDiffAt_const.mul (contDiffAt_fst.div contDiffAt_snd (hv x hx).ne'))
        ((hd x hx).prod (hv' _ hx)))
  obtain ⟨A,hA⟩ := linearized_equivalence E F hk0 hk one_pos hα hα' hv hf hv' hf' hs hr h
  obtain ⟨K,hK,he⟩ := compact_zeroth E F hα hα' hb
  have hl : Linearizes E F k q v g s (A.toContinuousLinearMap + K) := by
    intro w p
    change F.read (A w + K w) p = _
    rw [F.read_apply,map_add,HolderSpace.add_apply,← F.read_apply,
      ← F.read_apply,hA,he]
    simp only [linearized,sub_self,Real.rpow_zero,one_mul,b,a]
    ring
  rw [hL.unique E F hl]
  exact A.isFredholm.add_of_isCompactOperator hK

end PrescribedLp.Spherical
