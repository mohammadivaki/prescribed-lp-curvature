import PrescribedLp.LinearizedEquivalence
import PrescribedLp.UnitDerivative

/-! # The initial linearization in (3.3) -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 1050000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}

open scoped Manifold
open Bundle CovariantDerivative InnerProductSpace Finset
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)

theorem linearized_initial (hk0 : 0 < k) (hk : k ≤ n) (q : ℝ)
    (hα' : α ≤ 1) (hr : Ray s) (hs : ∀ x, ‖x‖ = 1 → s x = 1)
    (w : E.E) (p : RoundSphere n) :
    linearized k q (fun _ => 1) (fun _ => 1) s (E.read w) p =
      (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (E.read w ∘ Subtype.val) p -
        q * E.read w p := by
  let d : Pair n α := (HolderSpace.const 1,HolderSpace.const 1)
  have hd : Matches d (fun _ => 1) (fun _ => 1) := ⟨fun _ => rfl,fun _ => rfl⟩
  obtain ⟨U,hU⟩ := smooth_value hα' (n:=n) (f:=fun _ => 1) (fun _ _ => contDiffAt_const)
  have h₀ : ∀ x, x ≠ 0 → lift U x = s x := by
    intro x hx
    rw [lift_point _ hx,hU,← point_mul hx,hr.scale _ (norm_pos_iff.mpr hx),
      hs _ (norm_sphere_point _)]
  have he := hd.solves (u:=U) (hk0.trans_le hk) hk hα' (fun _ _ => one_pos)
    (fun _ _ => one_pos) (auxiliary_start hk0.ne' hk q) (fun p => by rw [lift_coe,hU])
  have ha := he.admissible (hk0.trans_le hk)
  obtain ⟨W,hw,-⟩ := E.exists_two (by decide) hα' w
  have hw' : lift W ∘ (Subtype.val : RoundSphere n → Ambient n) = E.read w ∘ Subtype.val :=
    funext fun a => E.match_lift hw _ (point_ne a)
  obtain ⟨r,e,hp⟩ := principal_exists U p (d.1 p)
  have hr' : r = fun _ => 1 := funext fun i => by
    rw [← hp.eigen,hessian_of_one hU,hd.shift]
    simp
  rw [← representation_linearized h₀ (E.match_lift hw) k q (fun _ => 1) (fun _ => 1),
    ha.linearized_apply hk hd hp,hr',lift_coe U,hU,← hw',← E.match_lift hw _ (point_ne p)]
  simp only [speedWeight_one hk0 hk,second_coe,← mul_sum,trace_laplace,Real.one_rpow,
    mul_one,div_one]

end PrescribedLp.Spherical
