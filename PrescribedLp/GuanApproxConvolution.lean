import PrescribedLp.Approximation
import PrescribedLp.UniformHolder

/-! # Smooth even approximations for the theorem quoted on p. 2 -/

open Filter Metric Topology Set MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff Convolution
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Spherical Approximation

variable {n : ℕ}
set_option maxHeartbeats 650000

namespace Approximation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Ambient n → E}

/-- Estimate the difference of two averages by averaging the differences. -/
theorem mollify_difference (φ : ContDiffBump (0 : Ambient n)) (hc : Continuous F)
    {x y : Ambient n} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ ball (0 : Ambient n) φ.rOut, dist (F (y + t)) (F (x + t)) ≤ B) :
    ‖mollify φ F y - mollify φ F x‖ ≤ B := by
  let G (t : Ambient n) := F (y + t) - F (x + t)
  have hg : Continuous G := (hc.comp (continuous_const.add continuous_id)).sub
    (hc.comp (continuous_const.add continuous_id))
  have hd := dist_convolution_le (x₀:=0) (z₀:=(0:E)) (μ:=volume) hB
    φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed hg.aestronglyMeasurable
    (fun t ht => by rw [dist_zero_right]; exact (dist_eq_norm_sub _ _).symm.le.trans (h t ht))
  have hi := (φ.hasCompactSupport_normed (μ:=volume)).convolutionExists_left_of_continuous_right (μ:=volume)
    (lsmul ℝ ℝ) (φ.continuous_normed (μ:=volume)).locallyIntegrable hc
  rw [dist_zero_right,convolution_def] at hd
  rw [mollify,convolution_def,convolution_def,← integral_sub (hi y) (hi x)]
  simpa only [G,sub_eq_add_neg,zero_add,map_neg,map_add] using hd

theorem mollify_derivative_bound (hc : Continuous F)
    (hh : ∀ x, ‖x‖ = 1 → HolderRegularAt 0 1 F x) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ φ : ContDiffBump (0 : Ambient n), φ.rOut ≤ δ →
      ∀ x, ‖x‖ = 1 → ‖fderiv ℝ (mollify φ F) x‖ ≤ B := by
  obtain ⟨C,hC⟩ := compact_holder (β:=1) (isCompact_sphere (0:Ambient n) 1) (g:=F)
    (fun _ hx => by simpa using hh _ (mem_sphere_zero_iff_norm.mp hx))
  let V := interior {z : Ambient n × Ambient n | dist (F z.1) (F z.2) ≤ (C:ℝ) * dist z.1 z.2 ^ ((1:ℝ≥0):ℝ)}
  have hm : ∀ᶠ u in 𝓝 ((0,0) : Ambient n × Ambient n), ∀ x ∈ sphere (0:Ambient n) 1,
      (x + u.1 + u.2,x + u.2) ∈ V := by
    refine (isCompact_sphere (0:Ambient n) 1).eventually_forall_of_forall_eventually ?_
    intro x hx
    have hc' : Continuous (fun u : (Ambient n × Ambient n) × Ambient n =>
        (u.2 + u.1.1 + u.1.2,u.2 + u.1.2)) := by fun_prop
    apply (hc'.continuousAt (x:=((0,0),x))).eventually
    exact isOpen_interior.eventually_mem (by simpa only [add_zero] using hC (a:=(x,x)) ⟨hx,hx⟩)
  rw [nhds_prod_eq] at hm
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨C,δ,C.2,hδ,fun φ hφ x hx => norm_fderiv_le_of_lip' ℝ C.2 ?_⟩
  have ha : ∀ᶠ y in 𝓝 x, y-x ∈ A :=
    (continuousAt_id.sub continuousAt_const).eventually (by simpa using hA)
  filter_upwards [ha] with y hy
  refine mollify_difference φ hc (mul_nonneg C.2 (norm_nonneg _)) ?_
  intro t ht
  have hv := hAB (a:=(y-x,t)) ⟨hy,hd (ball_subset_ball hφ ht)⟩ x
    (mem_sphere_zero_iff_norm.mpr hx)
  have hw : dist (F (x + (y-x) + t)) (F (x + t)) ≤ (C:ℝ) * dist (x+(y-x)+t) (x+t) ^ ((1:ℝ≥0):ℝ) :=
    interior_subset hv
  simpa [dist_eq_norm_sub] using hw

end Approximation

end PrescribedLp
