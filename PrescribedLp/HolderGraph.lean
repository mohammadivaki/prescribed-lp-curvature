import PrescribedLp.HolderRealization
import PrescribedLp.ClosedGraph
import PrescribedLp.SmoothSubspace

/-! # The value and derivative maps on the higher Hölder spaces -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform
variable {j : ℕ} {x : Ambient n}
  {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {z : Z}
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 12

/-- The factor through a continuous injection between Banach spaces is continuous. -/
theorem graph_factor [CompleteSpace Y] [CompleteSpace Z]
    (e : Y →L[ℝ] W) (f : Z →L[ℝ] W) (hf : Function.Injective f)
    (hx : ∀ x, ∃ y, f y = e x) :
    ∃ L : Y →L[ℝ] Z, ∀ x, f (L x) = e x := by
  let a := ContinuousLinearMap.fst ℝ Y Z
  let b := ContinuousLinearMap.snd ℝ Y Z
  let D := e ∘L a - f ∘L b
  let G := LinearMap.ker D.toLinearMap
  have : CompleteSpace ↥G := D.isClosed_ker.completeSpace_coe
  let P := a ∘L G.subtypeL
  let Q := b ∘L G.subtypeL
  have h (u : G) : e (P u) = f (Q u) :=
    sub_eq_zero.mp (show e (P u) - f (Q u) = 0 from u.property)
  have hi : Function.Injective P := fun u v hu =>
    Subtype.ext (Prod.ext hu (hf ((h u).symm.trans ((congrArg e hu).trans (h v)))))
  have hs : Function.Surjective P := by
    intro x
    obtain ⟨y,hy⟩ := hx x
    exact ⟨⟨(x,y),show e x - f y = 0 from sub_eq_zero.mpr hy.symm⟩,rfl⟩
  let A := ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨Q ∘L A.symm.toContinuousLinearMap,fun x => ?_⟩
  exact (h (A.symm x)).symm.trans (congrArg e (A.apply_symm_apply x))

theorem HolderModel.two_map (M : HolderModel n m 0 α ℝ) (hm : 3 ≤ m) (hα' : α ≤ 1) :
    ∃ L : M.E →L[ℝ] C2 n α, ∀ z, value (L z) = M.inc z := by
  apply graph_factor M.inc value value_inj
  intro u
  obtain ⟨U,hU,_⟩ := M.exists_two hm hα' u
  exact ⟨U,hU.symm⟩

theorem HolderModel.decompose [CompleteSpace Y]
    (M : HolderModel n (m+1) j α Y)
    (N : HolderModel n m (j+1) α (Ambient n →L[ℝ] Y))
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ e : M.E ≃L[ℝ] ↥N.compatible, ∀ w,
      (e w).val.1 = M.inc w ∧ ∀ x, x ≠ 0 →
        fderiv ℝ (radial j (M.inc w)) x = radial (j+1) (N.inc (e w).val.2) x := by
  have h₁ (x) : ∃ y, N.proj y = M.inc x :=
    (N.proj_range hα hα' _).mpr ((M.range_iff _).mp ⟨x,rfl⟩)
  have h₂ (y) : ∃ x, M.inc x = N.proj y :=
    (M.range_iff _).mpr ((N.proj_range hα hα' _).mp ⟨y,rfl⟩)
  obtain ⟨e,he⟩ := graph_factor M.inc N.proj N.proj_injective h₁
  have hi : Function.Injective e := fun x y h =>
    M.injective ((he x).symm.trans ((congrArg N.proj h).trans (he y)))
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := h₂ y
    exact ⟨x,N.proj_injective ((he x).trans hx)⟩
  let A := ContinuousLinearEquiv.ofBijective e (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨A,fun w => ⟨he w,fun x hx => ?_⟩⟩
  have hw : (A w).val.1 = M.inc w := he w
  rw [← hw]
  exact ((A w).property x hx).fderiv

end PrescribedLp.Spherical
