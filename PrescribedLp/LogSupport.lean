import PrescribedLp.Homotopy

/-! # The equation and the logarithm near a solution -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}


variable {w : Even n α} {x : Ambient n}
set_option maxHeartbeats 600000

theorem Problem.solved_near (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    ∀ᶠ u in 𝓝 (t,w), Solves k q (args d u.1 (samples n α u.2)) (solution k q d u.1 u.2) := by
  let F (z : ℝ × Even n α) := (z.1,samples n α z.2)
  have hc' : Continuous F := continuous_fst.prodMk ((samples n α).continuous.comp continuous_snd)
  have hc := (args_continuous d).comp hc'
  exact (hc.tendsto (t,w)).eventually
    (((h.solved ht (samples_apply w) h.alpha h.alpha'.le).1.implicit
      h.k_pos h.k_le h.hq h.alpha h.alpha').2)

theorem Problem.of_solved (h : Problem k q g d)
    (hs : Solves k q (args d t (samples n α w)) (solution k q d t w)) :
    Positive (blend g t) ∧ Auxiliary k q (Real.exp ∘ read n α w) (blend g t)
      (lift (solution k q d t w)) ∧ EK.Smooth 4 (lift (solution k q d t w)) ∧
      LogRep (solution k q d t w) (homotopy k q d t w) := by
  have hm := h.matches (samples_apply w) t
  obtain ⟨hv,hg⟩ := hs.1.positive hm
  have hu := hs.auxiliary h.hn h.k_le h.alpha'.le hm
  have hc : ClassOn 2 α g :=
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr h.alpha'.le) (h.regular.lower (by norm_num))
  have hd := fourth_of_solution hu h.k_pos h.k_le h.hq hv hg h.alpha h.alpha h.alpha'.le
    (exp_class w.val h.alpha h.alpha'.le) (hc.blend h.alpha h.alpha'.le t)
  have he := hu.even_of_data h.k_le h.hq hv hg
    (fun z hz => congrArg Real.exp (read_even w z hz))
    (fun z hz => by simp only [blend,h.even z hz])
  exact ⟨hg,hu,hd,logEven_rep hu.2.1 he hd h.alpha'.le⟩

theorem LogRep.ne_zero {u : C2 n α} (hu : LogRep u w) (hx : x ≠ 0) :
    Real.log (lift u x) = read n α w x := by
  have hh := hu (point x hx) (norm_sphere_point _)
  change Real.log (lift u _) = lift w.val _ at hh
  change _ = lift w.val x
  rwa [lift_coe,lift_coe,← lift_point _ hx,← lift_point _ hx] at hh

theorem Problem.log_regular (h : Problem k q g d)
    (hs : Solves k q (args d t (samples n α w)) (solution k q d t w)) :
    EK.Smooth 4 (read n α (homotopy k q d t w)) := by
  obtain ⟨_,ha,hd,hl⟩ := h.of_solved hs
  intro x hx
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  exact ((hd x hx).log (ha.2.1 _ hx).ne').congr_of_eventuallyEq
    ((eventually_ne_nhds hn).mono fun _ hy => (hl.ne_zero hy).symm)

end PrescribedLp.Spherical
