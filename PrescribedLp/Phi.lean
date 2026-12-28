import PrescribedLp.HomotopyFour
import PrescribedLp.Isotropic
import PrescribedLp.FixedEquation

/-! # The logarithmic homotopy on the even C⁴ space of p. 11 -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}
    {v e : C4 n α} {A : C4 n α →L[ℝ] C4 n α}
open scoped Manifold
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

theorem Problem.initial (h : Problem k q g d) : homotopy k q d 0 0 = 0 :=
  h.map.initial h.k_pos.ne' h.k_le h.hq even_inj

theorem Problem.initial_unique (h : Problem k q g d) (hk : k < n)
    (w : Even n α) (hw : homotopy k q d 0 w = w) : w = 0 := by
  have ht := Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have he := h.fixed ht hw
  rw [blend_zero] at he
  have hu := he.unit_of_smooth h.k_pos.ne' hk h.q_lower h.q_upper
    ((h.solution_aux ht w).2.lower (by norm_num))
  apply even_inj
  ext p
  change read n α w p = read n α 0 p
  have hl := h.rep_log ht w p (norm_sphere_point p)
  rw [hw,hu _ (norm_sphere_point p),Real.log_one] at hl
  rw [← hl,map_zero,Pi.zero_apply]

def phi (k : ℕ) (q : ℝ) (d : H n α ℝ) (t : ℝ) (w : C4 n α) : C4 n α :=
  liftHomotopy k q d t (embed4 n α w)

theorem Problem.restrict_phi (h : Problem k q g d) (ht : t ∈ Icc (0:ℝ) 1) (w : C4 n α) :
    embed4 n α (phi k q d t w) = homotopy k q d t (embed4 n α w) :=
  h.lift_eq ht _

theorem Problem.lift_continuous (h : Problem k q g d)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Even n α) :
    ContinuousAt (Function.uncurry (liftHomotopy k q d)) (t,w) := by
  let T := ContinuousLinearMap.fst ℝ ℝ (Even n α)
  let W := ContinuousLinearMap.snd ℝ ℝ (Even n α)
  have hc : ClassOn 2 α (reading W) :=
    sample0_class ((Spherical.even n α).subtypeL ∘L W) h.alpha h.alpha'.le
  exact (h.joint_four (τ:=T) (z:=(t,w)) (m:=0) ht h.alpha h.alpha'.le
    (by omega) hc).1

theorem Problem.phi_differentiable (h : Problem k q g d) :
    DifferentiableAt ℝ (phi k q d 0) 0 :=
  (h.joint_four (Z:=C4 n α) (b:=embed4 n α) (τ:=0) (z:=0) (β:=1) (m:=1)
    (show (0:ℝ) ∈ Icc 0 1 from left_mem_Icc.mpr zero_le_one) zero_lt_one le_rfl le_rfl
    (reading_four n α)).2 rfl

theorem unit_four (n : ℕ) (hα : α ≤ 1) :
    ∃ e : C4 n α, ∀ p : RoundSphere n, read n α (embed4 n α e) p = 1 := by
  obtain ⟨w,hw⟩ := unit_even n hα
  have hc : EK.Smooth 4 (read n α w) := by
    intro x hx
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    refine (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hn] with y hy
    change lift w.val y = 1
    rw [lift_point _ hy,← lift_coe]
    exact hw _
  exact ⟨ofEven w,by rw [ofEven_eq hc]; exact hw⟩

end PrescribedLp.Spherical
