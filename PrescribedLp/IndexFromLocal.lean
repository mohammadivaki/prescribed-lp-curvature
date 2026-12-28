import PrescribedLp.DegreePath

/-! # Excision at the unique fixed point and continuation to every t -/
open Metric Set Dynamics
noncomputable section
namespace PrescribedLp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E}

theorem index_from_local
    (hc : ∀ R : ℝ, ContinuousOn (Function.uncurry G) (Icc (0:ℝ) 1 ×ˢ closedBall 0 R))
    (hk : ∀ R : ℝ, IsCompact (closure ((Function.uncurry G) ''
      (Icc (0:ℝ) 1 ×ˢ closedBall 0 R))))
    (hb : ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, G t x = x → ‖x‖ < R)
    (hu : ∀ y, G 0 y = y → y = 0)
    (hd : ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, leraySchauderIndex (G 0) (ball 0 r) = -1) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ t ∈ Icc (0:ℝ) 1,
      (∀ x ∈ frontier (ball 0 R), G t x ≠ x) ∧
      leraySchauderIndex (G t) (ball 0 R) = -1 ∧ ∃ x ∈ ball (0:E) R, G t x = x := by
  have ht := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨R₀,h₀,hbound⟩ := hb
  refine ⟨R₀,h₀,fun R hle => ?_⟩
  have hR := h₀.trans_le hle
  have hb' : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, G t x = x → ‖x‖ < R :=
    fun t ht x hx => (hbound t ht x hx).trans_le hle
  have hc' := hc R
  have hk' := hk R
  have ha := admissible_of_apriori (H:=G) hc' hk' hb'
  obtain ⟨δ,hδ,hi⟩ := hd
  obtain ⟨r,hr,hlt⟩ := exists_between (lt_min hR hδ)
  have hex : {x ∈ ball (0:E) R | G 0 x = x} ⊆ ball 0 r := by
    rintro x ⟨_,hx⟩
    rw [hu x hx]
    exact mem_ball_self hr
  have h₀ : leraySchauderIndex (G 0) (ball 0 R) = -1 :=
    (leraySchauderIndex_excision (ha.at_mem ht) isOpen_ball
      (ball_subset_ball (hlt.le.trans (min_le_left _ _))) hex).trans
      (hi _ ⟨hr,hlt.trans_le (min_le_right _ _)⟩)
  have h₁ := (leraySchauderIndex_homotopy ha).symm.trans h₀
  intro t ht'
  refine ⟨fun x hx he => ?_,index_on_path (H:=G) hc' hk' hb' h₁ ht'⟩
  apply hx.2
  rw [isOpen_ball.interior_eq,mem_ball_zero_iff]
  exact hb' t ht' x he

end PrescribedLp
