import Mathlib.Analysis.Normed.Operator.Banach

/-! # Restriction of an injective operator to two Banach subspaces -/
noncomputable section
namespace PrescribedLp.Spherical

variable {E F B H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The common graph consists of triples (x,y,z) satisfying e x = i z
and f y = T z. Its projections onto the first two factors are continuous
linear bijections. -/
theorem graph_equivalence (e : E →L[ℝ] H) (f : F →L[ℝ] H)
    (i T : B →L[ℝ] H) (he : Function.Injective e) (hf : Function.Injective f)
    (hi : Function.Injective i) (hT : Function.Injective T)
    (hx : ∀ x, ∃ y z, e x = i z ∧ f y = T z)
    (hy : ∀ y, ∃ x z, e x = i z ∧ f y = T z) :
    ∃ L : E ≃L[ℝ] F, ∀ x, ∃ z, e x = i z ∧ f (L x) = T z := by
  let a := ContinuousLinearMap.fst ℝ E (F × B)
  let b := ContinuousLinearMap.fst ℝ F B ∘L ContinuousLinearMap.snd ℝ E (F × B)
  let c := ContinuousLinearMap.snd ℝ F B ∘L ContinuousLinearMap.snd ℝ E (F × B)
  let D := (e ∘L a - i ∘L c).prod (f ∘L b - T ∘L c)
  let G := LinearMap.ker D.toLinearMap
  have : CompleteSpace ↥G := D.isClosed_ker.completeSpace_coe
  let P := a ∘L G.subtypeL
  let Q := b ∘L G.subtypeL
  let R := c ∘L G.subtypeL
  have hg (u : G) : e (P u) = i (R u) ∧ f (Q u) = T (R u) := by
    have hu : (e (P u) - i (R u), f (Q u) - T (R u)) = 0 := u.property
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hu),sub_eq_zero.mp (congrArg Prod.snd hu)⟩
  have hm (x y z) (hu : e x = i z ∧ f y = T z) : (x,y,z) ∈ G := by
    change (e x - i z, f y - T z) = 0
    rw [hu.1,hu.2,sub_self,sub_self]
    rfl
  have hr {u v : G} (h : R u = R v) : u = v := by
    have h₁ := he ((hg u).1.trans ((congrArg i h).trans (hg v).1.symm))
    have h₂ := hf ((hg u).2.trans ((congrArg T h).trans (hg v).2.symm))
    exact Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h))
  have hp : Function.Injective P := fun u v h =>
    hr (hi ((hg u).1.symm.trans ((congrArg e h).trans (hg v).1)))
  have hq : Function.Injective Q := fun u v h =>
    hr (hT ((hg u).2.symm.trans ((congrArg f h).trans (hg v).2)))
  have hP : Function.Surjective P := by
    intro x
    obtain ⟨y,z,h⟩ := hx x
    exact ⟨⟨(x,y,z),hm x y z h⟩,rfl⟩
  have hQ : Function.Surjective Q := by
    intro y
    obtain ⟨x,z,h⟩ := hy y
    exact ⟨⟨(x,y,z),hm x y z h⟩,rfl⟩
  let A := ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr hp)
    (LinearMap.range_eq_top.mpr hP)
  let B' := ContinuousLinearEquiv.ofBijective Q (LinearMap.ker_eq_bot.mpr hq)
    (LinearMap.range_eq_top.mpr hQ)
  refine ⟨A.symm.trans B',fun x => ⟨R (A.symm x),?_,(hg (A.symm x)).2⟩⟩
  exact (congrArg e (A.apply_symm_apply x)).symm.trans (hg (A.symm x)).1

end PrescribedLp.Spherical
