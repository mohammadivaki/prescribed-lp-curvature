import PrescribedLp.Phi
import PrescribedLp.FifthEstimates
import PrescribedLp.CompactFifth

/-! # The admissible homotopy on p. 11

The estimates of Theorem 3.3 imply compactness. By Theorem 2.5 the
fixed points have a common C⁵ bound. We take an open ball in C⁴.
-/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Uniform

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

variable {w : C4 n α}

theorem Problem.log_phi (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : C4 n α) :
    ∀ x, ‖x‖ = 1 → (Real.log ∘ lift (solution k q d t (embed4 n α w))) x =
      realize4 n α (phi k q d t w) x := by
  change LogRep _ (embed4 n α (phi k q d t w))
  rw [h.restrict_phi ht]
  exact h.rep_log ht _

theorem Problem.phi_continuous (h : Problem k q g d) (R : ℝ) :
    ContinuousOn (Function.uncurry (phi k q d)) (Icc (0:ℝ) 1 ×ˢ closedBall 0 R) := by
  have hc : Continuous (fun z : ℝ × C4 n α => (z.1,embed4 n α z.2)) :=
    continuous_fst.prodMk ((embed4 n α).continuous.comp continuous_snd)
  intro z hz
  exact ((h.lift_continuous _ hz.1 _).comp (f:=fun a : ℝ × C4 n α => (a.1,embed4 n α a.2))
    (x:=z) hc.continuousAt).continuousWithinAt

theorem Problem.phi_fifth (h : Problem k q g d) (R : ℝ) :
    ∃ B, 0 < B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ w ∈ closedBall (0:C4 n α) R,
      SphereBound 5 (realize4 n α (phi k q d t w)) B := by
  obtain ⟨a,M,ha,_,hg⟩ := h.data
  obtain ⟨N,hN,hv⟩ := exp_bound n 4 R
  obtain ⟨B,hB,hb⟩ := auxiliary_fifth h.k_pos h.k_le h.q_lower
    (lt_min (Real.exp_pos (-R)) ha) (hN.trans_le (le_max_left N M))
  refine ⟨B,hB,fun t ht w hw => ?_⟩
  have hu : SphereBound 4 (realize4 n α w) ‖w‖ := read4_bound (asJet w)
  have hr : SphereBound 4 (realize4 n α w) R :=
    ⟨hu.scale,hu.smooth,fun _ hi _ hx => (hu.bound _ hi _ hx).trans (mem_closedBall_zero_iff.mp hw)⟩
  have hs := (h.solution_aux ht (embed4 n α w)).1
  have hs' := hs.change_data (v':=Real.exp ∘ realize4 n α w) (g':=blend g t ∘ NormedSpace.normalize)
    (fun _ _ => rfl) (fun _ hx => by rw [Function.comp_apply,on_unit hx])
  have he := hb _ _ _ (datum_mono (hv _ hr) (min_le_left _ _) (le_max_left _ _))
    (datum_mono (hg t ht) (min_le_right _ _) (le_max_right _ _)) (lift_ray _) hs'
  exact same_bound he (lift_ray (embed4 n α (phi k q d t w)).val) (h.log_phi ht w)

theorem Problem.phi_compact (h : Problem k q g d) (R : ℝ) :
    IsCompact (closure ((Function.uncurry (phi k q d)) '' (Icc (0:ℝ) 1 ×ˢ closedBall 0 R))) := by
  obtain ⟨B,hB,hb⟩ := h.phi_fifth R
  apply compact_of_fifth h.alpha' hB.le
  rintro _ ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
  exact hb _ ht _ hw

theorem Problem.fixed_phi (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : phi k q d t w = w) :
    homotopy k q d t (embed4 n α w) = embed4 n α w :=
  (h.restrict_phi ht _).symm.trans (congrArg (embed4 n α) hw)

theorem Problem.bound (h : Problem k (exponent k p) (rootDatum k f) d) (hp : 1 < p)
    (hpp : p < k + 1) (hf : Positive f) (hd : EK.Smooth 4 f) :
    ∃ R, 0 < R ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ w : C4 n α,
      phi k (exponent k p) d t w = w → ‖w‖ < R := by
  obtain ⟨B,hB,hb⟩ := fixed_fifth h.k_pos h.k_le hp hpp hf hd
  refine ⟨9*B+1,by positivity,fun t ht w hw => ?_⟩
  have ha := h.fixed ht (h.fixed_phi ht hw)
  have hs := hb _ ht h.alpha _ (h.solution_aux ht _).2 (h.even_solution ht _) ha
  have he := h.log_phi ht w
  rw [hw] at he
  have hu := same_bound hs (lift_ray (embed4 n α w).val) he
  exact (norm_of_fifth h.alpha'.le hB.le (u:=w) hu).trans_lt (lt_add_one _)

theorem Problem.phi_initial_unique (h : Problem k q g d) (hk : k < n)
    (w : C4 n α) (hw : phi k q d 0 w = w) : w = 0 := by
  apply embed4_injective
  rw [map_zero]
  exact h.initial_unique hk _ (h.fixed_phi (left_mem_Icc.mpr zero_le_one) hw)

end PrescribedLp.Spherical
