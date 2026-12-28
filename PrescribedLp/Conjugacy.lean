import PrescribedLp.Phi
import PrescribedLp.ChangeVariables
import PrescribedLp.LocalDegrees

/-! # The change of variables on pp. 11–12 -/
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

/-- The map v ↦ exp(φ₀(log v)), used on the open cone of positive functions. -/
def tilde (k : ℕ) (q : ℝ) (d : H n α ℝ) : C4 n α → C4 n α :=
  comp4 Real.exp ∘ phi k q d 0 ∘ comp4 Real.log

theorem Problem.phi_zero (h : Problem k q g d) : phi k q d 0 0 = 0 := by
  apply embed4_injective
  rw [h.restrict_phi (left_mem_Icc.mpr zero_le_one),map_zero,h.initial]

theorem Problem.tilde_one (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1) : tilde k q d e = e := by
  simp only [tilde,Function.comp_apply,log4_one h.alpha'.le he,h.phi_zero,exp4_zero h.alpha'.le he]

theorem Problem.tilde_at_one (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1)
    (hd : HasFDerivAt (phi k q d 0) A 0) : HasFDerivAt (tilde k q d) A e :=
  changed_derivative h.phi_zero hd (log4_one h.alpha'.le he)
    (exp4_deriv n h.alpha'.le) (log4_deriv h.alpha'.le he)

theorem Problem.tilde_differentiable (h : Problem k q g d) (hv : Within4 (Ioi 0) v) :
    DifferentiableAt ℝ (tilde k q d) v := by
  have hd : DifferentiableAt ℝ (phi k q d 0) (comp4 Real.log v) :=
    (h.joint_four (Z:=C4 n α) (b:=embed4 n α) (τ:=0) (z:=comp4 Real.log v) (β:=1) (m:=1)
      (show (0:ℝ) ∈ Icc 0 1 from left_mem_Icc.mpr zero_le_one) zero_lt_one le_rfl le_rfl
      (reading_four n α)).2 rfl
  exact ((any_four _).differentiable h.alpha'.le isOpen_univ exp4_smooth).comp v
    (hd.comp v (hv.differentiable h.alpha'.le isOpen_Ioi log4_smooth))

theorem Problem.tilde_support (h : Problem k q g d) (v : C4 n α) (p : RoundSphere n) :
    realize4 n α (tilde k q d v) p =
      lift (solution k q d 0 (embed4 n α (comp4 Real.log v))) p := by
  have ht := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  let w := embed4 n α (comp4 Real.log v)
  simp only [tilde,Function.comp_apply,(any_four _).eval h.alpha'.le exp4_smooth]
  change Real.exp (read n α (embed4 n α (phi k q d 0 (comp4 Real.log v))) p) = _
  rw [h.restrict_phi ht,← h.rep_log ht _ p (norm_sphere_point p)]
  exact Real.exp_log ((h.solution_aux ht w).1.2.1 _ (norm_sphere_point p))

def data4 (v : C4 n α) : Pair n α := (samples n α (embed4 n α v),HolderSpace.const 1)

def graph4 (k : ℕ) (q : ℝ) (d : H n α ℝ) (v : C4 n α) : Input n α :=
  (data4 v,(embed4 n α (tilde k q d v)).val)

theorem data4_matches (v : C4 n α) :
    Matches (data4 v) (realize4 n α v) (fun _ => 1) :=
  ⟨samples_apply _,fun _ => rfl⟩

theorem Problem.tilde_solves (h : Problem k q g d) (hv : Within4 (Ioi 0) v) :
    Solves k q (data4 v) (embed4 n α (tilde k q d v)).val := by
  let w := embed4 n α (comp4 Real.log v)
  have he (x : Ambient n) (hx : ‖x‖ = 1) :
      (Real.exp ∘ read n α w) x = realize4 n α v x := by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change Real.exp (realize4 n α (comp4 Real.log v) p) = realize4 n α v p
    rw [hv.eval h.alpha'.le log4_smooth]
    exact Real.exp_log (hv p)
  have hh := (h.solution_aux (left_mem_Icc.mpr zero_le_one) w).1
  rw [blend_zero] at hh
  exact (data4_matches v).solves h.hn h.k_le h.alpha'.le
    (fun x hx => hv ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩) (fun _ _ => one_pos)
    (hh.change_data he (fun _ _ => rfl)) (h.tilde_support v)

theorem Problem.tilde_auxiliary (h : Problem k q g d) (hv : Within4 (Ioi 0) v) :
    Auxiliary k q (realize4 n α v) (fun _ => 1) (realize4 n α (tilde k q d v)) :=
  (h.tilde_solves hv).auxiliary h.hn h.k_le h.alpha'.le (data4_matches v)

end PrescribedLp.Spherical
