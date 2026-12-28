import PrescribedLp.Degree

/-! # Restriction of the Leray–Schauder homotopy to [0,t] -/

open Dynamics Metric Set
noncomputable section
namespace PrescribedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → E → E} {t R : ℝ}

theorem index_on_path (hc : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ closedBall 0 R))
    (hk : IsCompact (closure ((Function.uncurry H) '' (Icc (0:ℝ) 1 ×ˢ closedBall 0 R))))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, H t x = x → ‖x‖ < R)
    (hi : leraySchauderIndex (H 1) (ball 0 R) = -1) (ht : t ∈ Icc (0:ℝ) 1) :
    leraySchauderIndex (H t) (ball 0 R) = -1 ∧ ∃ x ∈ ball (0:E) R, H t x = x := by
  let V := Icc (0:ℝ) 1 ×ˢ closedBall (0:E) R
  let F (z : ℝ × E) := (t * z.1,z.2)
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : t*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hs.1,(mul_le_mul_of_nonneg_right ht.2 hs.1).trans ((one_mul _).le.trans hs.2)⟩
  have hf : MapsTo F V V := fun z hz => ⟨he _ hz.1,hz.2⟩
  have ha : IsCompactAdmissibleHomotopyOn (fun s => H (t*s)) (ball 0 R) := by
    refine admissible_of_apriori (hc.comp (show Continuous F by unfold F; fun_prop).continuousOn hf)
      (hk.of_isClosed_subset isClosed_closure (closure_mono ?_))
      (fun s hs => hb _ (he s hs))
    rintro y ⟨z,hz,rfl⟩
    exact ⟨F z,hf hz,rfl⟩
  have ha' := admissible_of_apriori hc hk hb
  have heq := leraySchauderIndex_homotopy ha
  simp only [mul_zero,mul_one] at heq
  have hd := heq.symm.trans ((leraySchauderIndex_homotopy ha').trans hi)
  exact ⟨hd,exists_fixedPoint_of_leraySchauderIndex_ne_zero (ha'.at_mem ht) (by rw [hd]; norm_num)⟩

end PrescribedLp
