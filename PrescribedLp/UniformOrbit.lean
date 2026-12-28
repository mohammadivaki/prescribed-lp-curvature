import PrescribedLp.UniformLimit

/-! # Smooth dependence on the data, uniformly in the family parameter -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}

def rotateSolutions (k : ℕ) (q : ℝ) (h : α < β) (hβ : β < 1)
    (V G : Ambient n → Seq ℝ) : Endom n → Seq (C2 n α) :=
  apply (solve k q) ∘ inputs h hβ V G

theorem Family.rotation (h : Family k q V G S) (hα : 0 < α) (hab : α < β) (hβ : β < 1)
    (hv : ClassOn m 1 V) (hg : ClassOn m 1 G) :
    HolderRegularAt m (1 - (β:ℝ)) (rotateSolutions k q hab hβ V G) 1 ∧
    ∀ᶠ R : Endom n in 𝓝 1, ∀ t, Auxiliary k q (slice V t ∘ R) (slice G t ∘ R)
      (lift (rotateSolutions k q hab hβ V G R t)) := by
  let a := inputs hab hβ V G
  have ha : α < 1 := hab.trans hβ
  have he (t : K) := (h.solvable ha.le (inputs_one hab hβ hv hg) t).implicit
    h.k_pos h.k_le h.q_pos hα ha
  have hc : ∀ t, ContDiffAt ℝ (↑(m+1:ℕ)) (solve k q) (a 1 t) :=
    fun t => (he t).1.of_le (by simp)
  obtain ⟨hd,hnear⟩ := apply_smooth hc
  have hsol := all_near (a:=a 1) (P:=fun b => Solves k q b (solve k q b)) (fun t => (he t).2)
  have hr := inputs_class hab hβ hv hg
  have hδ : 0 < 1-(β:ℝ) := sub_pos.mpr (by simpa using NNReal.coe_lt_coe.mpr hβ)
  have hδ' : 1-(β:ℝ) ≤ 1 := sub_le_self _ β.2
  rw [Nat.cast_add,Nat.cast_one] at hd
  refine ⟨HolderRegularAt.smooth_comp hδ hδ' hd hr,?_⟩
  have hh : ContinuousAt a 1 := hr.cont.continuousAt
  filter_upwards [hh.eventually hnear,hh.eventually hsol,inputs_near hab hβ hv hg]
    with R he' hs hm t
  change Auxiliary _ _ _ _ (lift (apply (solve k q) (a R) t))
  rw [he' t]
  exact (hs t).auxiliary (h.k_pos.trans_le h.k_le) h.k_le ha.le (hm t)

theorem Family.rotated_second (h : Family k q V G S) (hα : α ≤ 1) (p : RoundSphere n) (j : ℕ)
    {w : C2 n α} {x : Ambient n} (hx : x ≠ 0)
    (hw : Auxiliary k q (slice V (idx j) ∘ turn p x) (slice G (idx j) ∘ turn p x) (lift w)) :
    fderiv ℝ (fderiv ℝ (S j)) x = Spherical.reconstruct p (x,w) := by
  obtain ⟨u,hu⟩ := (h.ray j).exists_lift_smooth hα
    ((h.smooth j).lower (by norm_num))
  have hs := (h.solves j).replace_support (lift_regular u)
    (fun y hy => (hu y (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero))).symm)
  obtain ⟨hv,hg⟩ := h.positive (idx j)
  have he : lift u =ᶠ[𝓝 x] S j := (eventually_ne_nhds hx).mono fun _ hz => hu _ hz
  rw [← he.fderiv.fderiv_eq]
  exact recover_hessian hs hv hg h.k_le h.q_pos p hx hw

end PrescribedLp.Uniform
