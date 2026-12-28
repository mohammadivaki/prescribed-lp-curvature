import PrescribedLp.JetComposition
import PrescribedLp.ValueEmbedding
import PrescribedLp.LogSolutionMap

/-! # The input and output of the logarithmic homotopy on p. 11 -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}


structure Problem (k : ℕ) (q : ℝ) (g : Ambient n → ℝ) (d : H n α ℝ) : Prop where
  k_pos : 0 < k
  k_le : k ≤ n
  q_lower : 1 < q
  q_upper : q < 2
  positive : Positive g
  even : SymmetricData g
  regular : EK.Smooth 4 g
  rep : ∀ p : RoundSphere n, d p = g p
  alpha : 0 < α
  alpha' : α < 1

theorem Problem.hq (h : Problem k q g d) : 0 < q := zero_lt_one.trans h.q_lower
theorem Problem.hn (h : Problem k q g d) : 0 < n := h.k_pos.trans_le h.k_le

def expValue (z : H n α ℝ) := compose Real.exp z

theorem expValue_smooth (z : H n α ℝ) : ContDiffAt ℝ ∞ expValue z ∧
    ∀ p, expValue z p = Real.exp (z p) :=
  compose_local fun _ => Eventually.of_forall fun _ => Real.contDiff_exp.contDiffAt

def args (d : H n α ℝ) (t : ℝ) (z : H n α ℝ) : Pair n α :=
  (expValue z,interpolate d t)

theorem args_continuous (d : H n α ℝ) : Continuous (Function.uncurry (args d)) :=
  ((continuous_iff_continuousAt.mpr fun z => (expValue_smooth z).1.continuousAt).comp
    continuous_snd).prodMk ((interpolate_continuous d).comp continuous_fst)

theorem Problem.matches (h : Problem k q g d) {z : H n α ℝ} {w : C2 n β}
    (hz : ∀ p : RoundSphere n, z p = lift w p) (t : ℝ) :
    Matches (args d t z) (Real.exp ∘ lift w) (blend g t) := by
  refine ⟨fun p => ?_,interpolate_apply h.rep t⟩
  exact ((expValue_smooth z).2 p).trans (congrArg Real.exp (hz p))

theorem exp_class (w : C2 n β) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ClassOn 2 β (Real.exp ∘ lift w) := by
  intro x hx
  exact HolderRegularAt.smooth_comp (u:=lift w) (v:=Real.exp) (m:=2)
    (NNReal.coe_pos.mpr hβ) (NNReal.coe_le_coe.mpr hβ') Real.contDiff_exp.contDiffAt
    (lift_class hβ' w x hx)

def support (k : ℕ) (q : ℝ) (d : H n α ℝ) (t : ℝ) (z : H n α ℝ) : C2 n α :=
  solve k q (args d t z)

theorem Problem.solved (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1)
    {z : H n α ℝ} {w : C2 n β} (hz : ∀ p : RoundSphere n, z p = lift w p)
    (hβ : 0 < β) (hβ' : β ≤ 1) :
    Solves k q (args d t z) (support k q d t z) ∧ EK.Smooth 4 (lift (support k q d t z)) := by
  have hg : ClassOn 2 β g :=
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr hβ') (h.regular.lower (by norm_num))
  exact (h.matches hz t).solved h.k_pos h.k_le h.q_lower h.alpha'.le hβ hβ'
    (fun _ _ => Real.exp_pos _) (blend_pos h.positive ht) (exp_class w hβ hβ')
    (hg.blend hβ hβ' t)

def logOutput (k : ℕ) (q : ℝ) (d : H n α ℝ) (z : ℝ × H n α ℝ) : H n α (Jet n) :=
  logView (support k q d z.1 z.2)

set_option maxHeartbeats 800000 in
theorem Problem.output_continuous (h : Problem k q g d) {z : H n α ℝ}
    (hs : Solves k q (args d t z) (support k q d t z)) :
    ContinuousAt (logOutput k q d) (t,z) := by
  have hd := (hs.implicit h.k_pos h.k_le h.hq h.alpha h.alpha').1
  have hc : ContinuousAt (Function.uncurry (support k q d)) (t,z) :=
    hd.continuousAt.comp (f:=Function.uncurry (args d)) (x:=(t,z)) (args_continuous d).continuousAt
  exact (logView_smooth hs.2.2.1).1.continuousAt.comp (f:=Function.uncurry (support k q d)) (x:=(t,z)) hc

def samples (n : ℕ) (α : ℝ≥0) : Even n α →L[ℝ] H n α ℝ :=
  value ∘L (even n α).subtypeL

theorem samples_apply (w : Even n α) (p : RoundSphere n) : samples n α w p = lift w.val p :=
  (lift_coe w.val p).symm

def solution (k : ℕ) (q : ℝ) (d : H n α ℝ) (t : ℝ) (w : Even n α) : C2 n α :=
  support k q d t (samples n α w)

theorem Problem.solution_aux (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    Auxiliary k q (Real.exp ∘ read n α w) (blend g t) (lift (solution k q d t w)) ∧
    EK.Smooth 4 (lift (solution k q d t w)) := by
  obtain ⟨hs,hd⟩ := h.solved ht (samples_apply w) h.alpha h.alpha'.le
  exact ⟨hs.auxiliary h.hn h.k_le h.alpha'.le (h.matches (samples_apply w) t),hd⟩

end PrescribedLp.Spherical
