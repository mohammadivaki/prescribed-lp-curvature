import PrescribedLp.Problem
import PrescribedLp.Isometric

/-! # The logarithmic homotopy on the even subspace -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}


set_option maxHeartbeats 650000

theorem Problem.even_solution (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    SymmetricData (lift (solution k q d t w)) := by
  apply (h.solution_aux ht w).1.even_of_data h.k_le h.hq (fun _ _ => Real.exp_pos _)
    (blend_pos h.positive ht)
  · intro x hx
    simp only [Function.comp_apply,read_even w x hx]
  · intro x hx
    simp only [blend,h.even x hx]

def LogRep (u : C2 n α) (w : Even n α) : Prop :=
  ∀ x, ‖x‖ = 1 → Real.log (lift u x) = read n α w x

open Classical in
def logEven (u : C2 n α) : Even n α :=
  if h : ∃ w, LogRep u w then h.choose else 0

theorem logEven_rep {u : C2 n α} (hu : Positive (lift u)) (he : SymmetricData (lift u))
    (h₄ : EK.Smooth 4 (lift u)) (hα : α ≤ 1) : LogRep u (logEven u) := by
  have hc : EK.Smooth 3 (Real.log ∘ lift u) :=
    fun x hx => ((h₄ x hx).of_le (by norm_num : (3:WithTop ℕ∞) ≤ 4)).log (hu x hx).ne'
  obtain ⟨w,hw⟩ := smooth_value hα (f:=Real.log ∘ lift u) hc
  have hh (x : Ambient n) (hx : ‖x‖ = 1) : Real.log (lift u x) = lift w x := by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact ((lift_coe w p).trans (hw p)).symm
  have hev : SymmetricData (lift w) := fun x hx => by
    rw [← hh _ (by rwa [norm_neg]),he x hx,hh x hx]
  have hs : ∃ z, LogRep u z := ⟨⟨w,hev⟩,hh⟩
  rw [logEven,dite_eq_left hs]
  exact hs.choose_spec

def homotopy (k : ℕ) (q : ℝ) (d : H n α ℝ) (t : ℝ) (w : Even n α) : Even n α :=
  logEven (solution k q d t w)

theorem Problem.rep_log (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    LogRep (solution k q d t w) (homotopy k q d t w) :=
  logEven_rep (h.solution_aux ht w).1.2.1 (h.even_solution ht w) (h.solution_aux ht w).2 h.alpha'.le

theorem Problem.map (h : Problem k q g d) :
    LogSolutionMap k q g (read n α) (homotopy k q d) :=
  fun _ ht w => ⟨_,(h.solution_aux ht w).1,h.rep_log ht w⟩

theorem Problem.view_eq (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    view n α (homotopy k q d t w) = logOutput k q d (t,samples n α w) :=
  view_log (h.solution_aux ht w).1.2.1 (h.rep_log ht w)

theorem Problem.continuous (h : Problem k q g d) (R : ℝ) :
    ContinuousOn (Function.uncurry (homotopy k q d))
      (Icc (0:ℝ) 1 ×ˢ closedBall (0:Even n α) R) := by
  let F (z : ℝ × Even n α) := (z.1,samples n α z.2)
  have hc : Continuous F := continuous_fst.prodMk ((samples n α).continuous.comp continuous_snd)
  apply (view n α).isometry.isEmbedding.isInducing.continuousOn_iff.mpr
  have he : ContinuousOn (logOutput k q d ∘ F) (Icc (0:ℝ) 1 ×ˢ closedBall (0:Even n α) R) := by
    intro z hz
    have hs := (h.solved hz.1 (samples_apply z.2) h.alpha h.alpha'.le).1
    exact ((h.output_continuous hs).comp (f:=F) (x:=z) hc.continuousAt).continuousWithinAt
  exact he.congr fun z hz => h.view_eq hz.1 z.2

theorem Problem.compact (h : Problem k q g d) (R : ℝ) :
    IsCompact (closure ((Function.uncurry (homotopy k q d)) ''
      (Icc (0:ℝ) 1 ×ˢ closedBall (0:Even n α) R))) := by
  obtain ⟨β,hβ,hβα⟩ := exists_between h.alpha
  let K := closure (inclusion hβα.le '' closedBall (0:C2 n α) R)
  have hK : IsCompact K := (inclusion_compact hβα).isCompact_closure_image_closedBall R
  let F (z : ℝ × C2 n β) := (z.1,upgrade h.alpha'.le z.2)
  have hc : Continuous F :=
    continuous_fst.prodMk ((upgrade h.alpha'.le).continuous.comp continuous_snd)
  have he : ContinuousOn (logOutput k q d ∘ F) (Icc (0:ℝ) 1 ×ˢ K) := by
    intro z hz
    have hs := (h.solved hz.1 (upgrade_apply h.alpha'.le z.2) hβ
      (hβα.le.trans h.alpha'.le)).1
    exact ((h.output_continuous hs).comp (f:=F) (x:=z) hc.continuousAt).continuousWithinAt
  have hh := (view n α).isometry.isClosedEmbedding.isCompact_preimage
    ((isCompact_Icc.prod hK).image_of_continuousOn he)
  apply hh.closure_of_subset
  rintro _ ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
  have hw' : w.val ∈ closedBall (0:C2 n α) R := by
    rw [mem_closedBall_zero_iff]
    exact mem_closedBall_zero_iff.mp hw
  refine ⟨(t,inclusion hβα.le w.val),⟨ht,subset_closure (mem_image_of_mem _ hw')⟩,?_⟩
  have hu : upgrade h.alpha'.le (inclusion hβα.le w.val) = samples n α w := by
    ext p
    rw [upgrade_apply,inclusion_lift,samples_apply]
  change logOutput k q d (t,upgrade h.alpha'.le (inclusion hβα.le w.val)) =
    view n α (homotopy k q d t w)
  rw [hu,h.view_eq ht]

end PrescribedLp.Spherical
