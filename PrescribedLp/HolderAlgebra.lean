import PrescribedLp.Higher
import PrescribedLp.TraceCommute

/-! # Local Hölder classes and directional derivatives -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000


section
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F G : E → Y} {z : E}

theorem holder_add (hδ : 0 < δ) (hδ' : δ ≤ 1) (hf : HolderRegularAt m δ F z)
    (hg : HolderRegularAt m δ G z) : HolderRegularAt m δ (fun x => F x + G x) z :=
  HolderRegularAt.smooth_comp (v:=fun p : Y × Y => p.1 + p.2) hδ hδ'
    (contDiffAt_fst.add contDiffAt_snd) (hf.prod hg)

theorem holder_sub (hδ : 0 < δ) (hδ' : δ ≤ 1) (hf : HolderRegularAt m δ F z)
    (hg : HolderRegularAt m δ G z) : HolderRegularAt m δ (fun x => F x - G x) z :=
  HolderRegularAt.smooth_comp (v:=fun p : Y × Y => p.1 - p.2) hδ hδ'
    (contDiffAt_fst.sub contDiffAt_snd) (hf.prod hg)

theorem holder_mul {f g : E → ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hf : HolderRegularAt m δ f z) (hg : HolderRegularAt m δ g z) :
    HolderRegularAt m δ (fun x => f x * g x) z :=
  HolderRegularAt.smooth_comp (v:=fun p : ℝ × ℝ => p.1 * p.2) hδ hδ'
    (contDiffAt_fst.mul contDiffAt_snd) (hf.prod hg)

theorem holder_sum {ι : Type} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (t : Finset ι) {U : ι → E → Y} (h : ∀ i, HolderRegularAt m δ (U i) z) :
    HolderRegularAt m δ (fun x => ∑ i ∈ t, U i x) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      HolderRegularAt.of_contDiff (a:=z) (m:=m) hδ' (contDiffAt_const (c:=(0:Y)))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact holder_add hδ hδ' (h i) ih

theorem holder_apply {F : E → Y →L[ℝ] Z} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hf : HolderRegularAt m δ F z) (y : Y) :
    HolderRegularAt m δ (fun x => F x y) z :=
  HolderRegularAt.smooth_comp (v:=fun p : Y →L[ℝ] Z => p y) hδ hδ'
    (contDiffAt_id.clm_apply contDiffAt_const) hf

end

theorem dir_holder (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hf : HolderRegularAt (m+1) δ f x) (v : Ambient n) :
    HolderRegularAt m δ (dir v f) x := holder_apply hδ hδ' hf.deriv v

theorem dual_components (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hf : ∀ v, HolderRegularAt m δ (dir v f) x) :
    HolderRegularAt m δ (fderiv ℝ f) x := by
  let e (i : Idx n) : Form n := EuclideanSpace.proj i
  have he : fderiv ℝ f = fun y => ∑ i, dir (axis i) f y • e i := by
    funext y
    ext z
    have h := map_sum (ContinuousLinearMap.apply ℝ ℝ z)
      (fun i => dir (axis i) f y • e i) Finset.univ
    refine Eq.trans ?_ h.symm
    conv_lhs => rw [← axis_expansion z,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℝ f y (z i • axis i) = dir (axis i) f y * z i
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [he]
  apply holder_sum hδ hδ' Finset.univ (U:=fun i y => dir (axis i) f y • e i)
  intro i
  exact HolderRegularAt.smooth_comp (v:=fun t : ℝ => t • e i) hδ hδ'
    (contDiffAt_id.smul contDiffAt_const) (hf _)

end PrescribedLp.Spherical
