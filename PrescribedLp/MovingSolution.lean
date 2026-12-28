import PrescribedLp.MovingData
import PrescribedLp.MovingLog

/-! # Joint regularity of the Hessian of the logarithmic homotopy

For fixed p we move x/‖x‖ to p, solve the rotated equation and undo the
rotation. Spatial derivatives can then be taken in a fixed Hölder space.
-/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ} {γ : ℝ≥0}
  {z : Z} {τ : Z →L[ℝ] ℝ} {b : Z →L[ℝ] Even n α}

def jointHess (k : ℕ) (q : ℝ) (d : H n α ℝ)
    (τ : Z →L[ℝ] ℝ) (b : Z →L[ℝ] Even n α) (u : Z × Ambient n) : Hess n :=
  fderiv ℝ (fderiv ℝ (read n α (homotopy k q d (τ u.1) (b u.1)))) u.2

theorem Problem.joint_hess (h : Problem k q g d) (ht : τ z ∈ Icc (0:ℝ) 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hm : m ≤ 3) (hb : ClassOn m β (reading b))
    (p : RoundSphere n) : ContDiffAt ℝ m (jointHess k q d τ b) (z,p.val) := by
  obtain ⟨γ,hγ,hl⟩ := exists_between (lt_min h.alpha hβ)
  have hc := hl.trans_le (min_le_left _ _)
  have he := hl.trans_le (min_le_right _ _)
  have hg : ClassOn m β g := ClassOn.of_smooth (NNReal.coe_le_coe.mpr hβ')
    (h.regular.lower (by exact_mod_cast (show m+1 ≤ 4 by omega)))
  have hγ' := hc.trans h.alpha'
  let a := movingData hγ'.le g τ b p
  let y := (z,p.val)
  have ha : ContDiffAt ℝ m a y := moving_smooth hγ'.le he hβ' hb hg p
  have ham := moving_matches (τ:=τ) hγ'.le he hβ' hb hg p
  have ha0 : Matches (a y) (Real.exp ∘ read n α (b z)) (blend g (τ z)) := by
    have h₀ := ham.self_of_nhds z
    rw [turn_self] at h₀
    exact h₀
  have hs := (h.solution_aux ht (b z)).1
  let s := inclusion hc.le (solution k q d (τ z) (b z))
  have hs' : Solves k q (a y) s := ha0.solves h.hn h.k_le hγ'.le
    (fun _ _ => Real.exp_pos _) (blend_pos h.positive ht) hs (fun _ => by unfold s; rw [inclusion_lift])
  obtain ⟨hd,hnear⟩ := hs'.implicit h.k_pos h.k_le h.hq hγ hγ'
  let U := solve k q ∘ a
  have hu : ContDiffAt ℝ m U y := (hd.of_le (by simp)).comp y ha
  have hp : Positive (lift (U y)) := by
    change Positive (lift (solve k q (a y)))
    rw [hs'.eq h.k_le h.hq]
    exact hs'.2.2.1
  have hh : ContDiffAt ℝ m (fun u : Z × Ambient n => rotatedLog p (u.2,U u)) y := by
    have h₁ : ContDiffAt ℝ m (rotatedLog p) (p.val,U y) := (rotatedLog_smooth p hp).of_le (by simp)
    exact h₁.comp (f:=fun u : Z × Ambient n => (u.2,U u)) y (contDiffAt_snd.prodMk hu)
  apply hh.congr_of_eventuallyEq
  have hc' : Continuous (fun u : Z × Ambient n => (τ u.1,b u.1)) :=
    (τ.continuous.prodMk b.continuous).comp continuous_fst
  have hw := (hc'.tendsto y).eventually (h.solved_near ht (b z))
  have hxm : Tendsto Prod.snd (𝓝 y) (𝓝 p.val) := continuous_snd.tendsto _
  filter_upwards [hw,ha.continuousAt.eventually hnear,hxm.eventually ham,
    hxm.eventually (eventually_ne_nhds (point_ne p))] with u hu' ha' he' hx
  obtain ⟨hg',hs'',_,hl'⟩ := h.of_solved hu'
  exact log_hessian_eq hs'' (fun _ _ => Real.exp_pos _) hg' hl' h.k_le h.hq hc.le p hx
    (ha'.auxiliary h.hn h.k_le hγ'.le (he' u.1))

end PrescribedLp.Spherical
