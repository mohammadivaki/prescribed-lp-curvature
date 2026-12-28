import PrescribedLp.Degree

/-! # The two local Leray–Schauder degrees on p. 11

Both changes of variables have derivative the identity at the constant
functions. The two local degrees reduce to the same linear index.
-/
open Set Metric Topology Filter Dynamics
noncomputable section
namespace PrescribedLp

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : E →L[ℝ] F} {L : F → E}
    {Φ P Q : E → E} {A : E →L[ℝ] E} {a e : E} {ρ : ℝ}

theorem changed_derivative (hf : Φ 0 = 0) (hd : HasFDerivAt Φ A 0)
    (hq : Q a = 0) (hp : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0)
    (hdq : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) a) :
    HasFDerivAt (P ∘ Φ ∘ Q) A a := by
  have hd' : HasFDerivAt Φ A (Q a) := by rwa [hq]
  have hp' : HasFDerivAt P (ContinuousLinearMap.id ℝ E) ((Φ ∘ Q) a) := by
    rwa [Function.comp_apply,hq,hf]
  simpa only [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] using
    hp'.comp a (hd'.comp a hdq)

theorem local_degrees [CompleteSpace E] (hj : IsCompactOperator J) (hl : Continuous L)
    (he : Φ = L ∘ J) (hf : Φ 0 = 0) (hd : HasFDerivAt Φ A 0) (ha : ExpandingLine A e ρ)
    (hp : P 0 = a) (hq : Q a = 0) (hc : Continuous P) (hu : ∀ᶠ u in 𝓝 a, ContinuousAt Q u)
    (hdp : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0)
    (hdq : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) a) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ,
      leraySchauderIndex Φ (ball 0 r) = leraySchauderIndex (P ∘ Φ ∘ Q) (ball a r) ∧
        leraySchauderIndex (P ∘ Φ ∘ Q) (ball a r) = -1 := by
  have hc' : Continuous Φ := he.symm ▸ hl.comp J.continuous
  have hk : IsCompact (closure (Φ '' ball 0 1)) := by
    rw [he,image_comp]
    exact ((hj.isCompact_closure_image_ball 1).image hl).closure_of_subset (image_mono subset_closure)
  have hA := isCompact_closure_fderiv_image_of_isCompact zero_lt_one hk hd
  have hb : ∀ᶠ y in 𝓝 a, Q y ∈ ball (0:E) 1 :=
    hdq.continuousAt.eventually (show ∀ᶠ v in 𝓝 (Q a), v ∈ ball (0:E) 1 by
      rw [hq]; exact ball_mem_nhds _ zero_lt_one)
  obtain ⟨r₀,hr₀,hb'⟩ := Metric.eventually_nhds_iff.mp (hu.and hb)
  have hf' : (P ∘ Φ ∘ Q) a = a := by simp only [Function.comp_apply,hq,hf,hp]
  have hc'' : ContinuousOn (P ∘ Φ ∘ Q) (ball a r₀) :=
    fun _ hx => (hc.continuousAt.comp (hc'.continuousAt.comp (hb' hx).1)).continuousWithinAt
  have hk' : IsCompact (closure ((P ∘ Φ ∘ Q) '' ball a r₀)) := by
    apply (hk.image hc).closure_of_subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,subset_closure ⟨_,(hb' hx).2,rfl⟩,rfl⟩
  obtain ⟨r₁,hr₁,_,h₁⟩ := leraySchauderIndex_eq_linear_of_hasFDerivAt zero_lt_one
    hc'.continuousOn hk hf hd hA ha.sub_injective
  obtain ⟨r₂,hr₂,_,h₂⟩ := leraySchauderIndex_eq_linear_of_hasFDerivAt hr₀
    hc'' hk' hf' (changed_derivative hf hd hq hdp hdq) hA ha.sub_injective
  have hA' : IsCompactOperator A :=
    (isCompactOperator_iff_image_closedBall_subset_compact A.toLinearMap zero_lt_one).mpr
      ⟨_,hA,subset_closure⟩
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,fun r hr => ?_⟩
  have h₁' := (h₁ r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_left _ _)⟩).2.2.2
  have h₂' := (h₂ r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_right _ _)⟩).2.2.2
  exact ⟨h₁'.trans h₂'.symm,h₂'.trans (ha.linear_index hA' hr.1)⟩

end PrescribedLp
