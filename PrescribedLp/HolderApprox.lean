import PrescribedLp.Approximation
import PrescribedLp.SmoothJets
import PrescribedLp.RadialHolder
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-! # Smooth approximations with a common Hölder bound -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Approximation

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {α : ℝ≥0} {n : ℕ}

theorem continuous_outer (u : H n α ℝ) :
    ∃ g : Ambient n → ℝ, Continuous g ∧ EqOn g (radial 0 u) (outer n) := by
  let c : ContDiffBump (0:Ambient n) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let g (x : Ambient n) := (1-c x)*radial 0 u x
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      have hh : g =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [c.eventuallyEq_one_of_mem_ball (mem_ball_self c.rIn_pos)] with x he
        simp [g,he]
      exact continuousAt_const.congr hh.symm
    exact (continuousAt_const.sub c.continuous.continuousAt).mul (radial_cont _ _ hx)
  · intro x hx
    have hc := c.zero_of_le_dist (x:=x) (by rwa [dist_zero_right])
    simp [g,hc]

theorem holder_approximation (hα : α ≤ 1) (u : H n α ℝ) :
    ∃ (v : ℕ → H n α ℝ) (M : ℝ), (∀ j, ‖v j‖ ≤ M) ∧
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v j : RoundSphere n → ℝ)) ∧
      ∀ p : RoundSphere n, Tendsto (fun j => v j p) atTop (𝓝 (u p)) := by
  obtain ⟨g,hg,hgu⟩ := continuous_outer u
  let r (j : ℕ) : ℝ := min (1/2) (1/(j+1:ℝ))
  have hr (j) : 0 < r j := by unfold r; positivity
  let φ (j : ℕ) : ContDiffBump (0:Ambient n) := ⟨r j/2,r j,half_pos (hr j),half_lt_self (hr j)⟩
  have ht : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (hr j).le) (fun _ => min_le_right _ _)
  let G (j) := mollify (φ j) g
  have hc (j) : ContDiff ℝ ∞ (G j) := mollify_smooth _ hg
  choose v hv using fun j => scalar_lift (u:=G j) hα
    (fun _ _ => (hc j).contDiffAt.of_le (by simp))
  have ho (p : RoundSphere n) : (p:Ambient n) ∈ outer n :=
    ball_outer p (mem_ball_self (by norm_num))
  have he (p : RoundSphere n) : g p = u p := (hgu (ho p)).trans (radial_coe _ _ _)
  have hlim (p : RoundSphere n) : Tendsto (fun j => v j p) atTop (𝓝 (u p)) := by
    simp only [hv,← he p]
    exact ContDiffBump.convolution_tendsto_right_of_continuous ht hg p
  have hold (j) (p q : RoundSphere n) :
      ‖v j p - v j q‖ ≤ 4 * ‖u‖ * dist p q ^ (α:ℝ) := by
    rw [← dist_eq_norm,hv,hv]
    apply ContDiffBump.dist_normed_convolution_le_of_dist_sub_le hg (φ j)
    intro t ht
    have hi (z : RoundSphere n) : (z:Ambient n) - t ∈ outer n := by
      apply ball_outer z
      rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      exact (mem_ball_zero_iff.mp ht).trans_le ((min_le_left _ _).trans (by norm_num))
    rw [hgu (hi p),hgu (hi q)]
    have hh := (lift_holder hα u (Subset.refl (outer n))).dist_le (hi p) (hi q)
    rw [dist_sub_right] at hh
    exact_mod_cast hh
  have hval (j) (p : RoundSphere n) : ‖v j p‖ ≤ 3*‖u‖ := by
    have hh : dist (v j p) (g p) ≤ 2*‖u‖ := by
      rw [hv]
      apply ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable
      intro z hz
      have hz' : z ∈ outer n := ball_outer p <| mem_ball.mpr ((mem_ball.mp hz).trans_le
        ((min_le_left _ _).trans (by norm_num : (1:ℝ)/2 ≤ 2*(1/4))))
      rw [hgu hz',he,radial_eq _ _ (outer_ne hz'),pow_zero,one_smul,two_mul]
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (u.norm_apply_le _) (u.norm_apply_le _))
    have hk := dist_triangle (v j p) (g p) 0
    rw [he,dist_zero_right,dist_zero_right] at hk
    rw [he] at hh
    linarith only [hk,hh,u.norm_apply_le p]
  refine ⟨v,3*‖u‖+4*‖u‖,fun j => HolderSpace.norm_le_of_norm_le_of_norm_sub_le
    (by positivity) (by positivity) (hval j) (hold j),?_,hlim⟩
  intro j
  rw [show (v j : RoundSphere n → ℝ) = G j ∘ Subtype.val from funext (hv j)]
  exact (hc j).contMDiff.comp contMDiff_coe_sphere

end PrescribedLp.Spherical
