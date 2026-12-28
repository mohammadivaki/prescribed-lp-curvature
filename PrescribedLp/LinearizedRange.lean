import PrescribedLp.LinearRegularity
import PrescribedLp.HolderRealization

/-! # The image of the linearized operator on higher Hölder spaces -/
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

variable {T : Lin n α} {A : Coef n α} {c : H n α ℝ}

theorem Represents.maps_higher (h : Represents T A c) (hα : 0 < α) (hα' : α ≤ 1)
    (hA : ∀ i j, ClassOn m α (radial 0 (A i j)))
    (hc : ClassOn m α (radial 2 c)) (hw : ClassOn (m+2) α (lift W)) :
    ClassOn m α (radial 0 ((-T) W)) := by
  let L (y : Ambient n) :=
    (∑ i, ∑ j, radial 0 (A i j) y *
      fderiv ℝ (fderiv ℝ (lift W)) y (axis i) (axis j)) - radial 2 c y * lift W y
  have hδ := NNReal.coe_pos.mpr hα
  have hδ' : (α:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα'
  have hl : ClassOn m α L := by
    intro x hx
    refine holder_sub hδ hδ' ?_ (holder_mul hδ hδ' (hc _ hx)
      ((hw.lower hα' (by omega : m ≤ m+2)) x hx))
    refine holder_sum hδ hδ' _ fun i => holder_sum hδ hδ' _ fun j => ?_
    exact holder_mul hδ hδ' (hA i j x hx)
      (holder_apply hδ hδ' (holder_apply hδ hδ' (hw x hx).deriv.deriv (axis i)) (axis j))
  apply hl.radial hα hα'
  intro p
  change -(T W p) = L p
  rw [h.equation,neg_sub]
  simp only [L,contract,matrix,Matrix.of_apply,second_coe,lift_coe,radial_coe]

theorem Admissible.maps_higher (h : Admissible (d,U)) (hk0 : 0 < k) (hk : k ≤ n)
    (hq : 0 < q) (hα : 0 < α) (hα' : α ≤ 1) (hm : Matches d v g)
    (hv : ClassOn m α v) (hg : ClassOn m α g) (hs : ClassOn (m+2) α (lift U))
    (hw : ClassOn (m+2) α (lift W)) :
    ClassOn m α (radial 0 ((-partialSupport k q hα' (d,U)) W)) :=
  (h.represents hk0 hk hq hα hα').maps_higher hα hα'
    (h.coefficients_holder hk hα' hα hα' hm hv hs)
    (h.zeroth_holder q hα hα' hm hv hg hs) hw

end PrescribedLp.Spherical
