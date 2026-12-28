import PrescribedLp.UniformHessian
import PrescribedLp.UniformBounds

/-! # Two additional derivatives and a uniform Hölder estimate -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}

theorem lift_order {F : E → Seq Y} {D : E → Seq (E →L[ℝ] Y)}
    (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt F (gather E Y (D y)) y)
    (hh : HolderRegularAt m δ D x) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    HolderRegularAt (m+1) δ F x := by
  have hc := HolderRegularAt.smooth_comp hδ hδ'
    ((gather E Y).contDiff.contDiffAt (n:=(m:WithTop ℕ∞)+1)) hh
  apply HolderRegularAt.of_deriv
  · exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hd,fun _ hz => hz⟩,hc.cont⟩
  exact hc.congr (hd.mono fun _ hy => hy.fderiv)

theorem lift_hessian {x : Ambient n} (h : NearBounds 2 S x M)
    {H : Ambient n → Seq (Hess n)} (hr : HolderRegularAt m δ H x)
    (hh : ∀ᶠ y in 𝓝 x, ∀ j, fderiv ℝ (fderiv ℝ (S j)) y = H y (idx j))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) : HolderRegularAt (m+2) δ (bundle S) x := by
  let D := bundle (fun i => fderiv ℝ (S i))
  have hd : ∀ᶠ z in 𝓝 x, ∀ j, HasFDerivAt (fun y => D y (idx j)) (H z (idx j)) z := by
    filter_upwards [h,hh,h.deriv.values.eventually_nhds] with z hz hz' he j
    rw [← hz']
    exact (((hz j).1.fderiv_right (m:=1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.congr_of_eventuallyEq (he.mono fun y hy => hy j)
  have hg : ∀ᶠ y in 𝓝 x, HasFDerivAt D (gather _ _ (H y)) y := by
    filter_upwards [hd.eventually_nhds,hr.cont.eventually (by simp)] with y hy hy'
    exact has_derivative hy hy'.continuousAt
  exact lift_order h.derivative (lift_order hg hr hδ hδ') hδ hδ'

theorem Family.radial (h : Family k q V G S) :
    ∃ B, 0 < B ∧ ∀ j, SphereBound 2 (S j) B := by
  obtain ⟨_,_,A,_,_,hA,he⟩ := h.estimates
  obtain ⟨B,hB,hb⟩ := radial_bound n hA
  exact ⟨B,hB,fun j => hb _ (h.ray j)
    (EK.field_auxiliary hA (he j).2.2 ((h.smooth j).lower (by norm_num))).toBounds⟩

theorem Family.regular (h : Family k q V G S) (hv : ClassOn m 1 V) (hg : ClassOn m 1 G)
    (hδ : 0 < δ) (hδ' : δ < 1) : ClassOn (m+2) δ (bundle S) := by
  obtain ⟨B,_,hB⟩ := h.radial
  intro x hx
  obtain ⟨H,hr,he⟩ := h.hessian hv hg hδ hδ' ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  exact lift_hessian (SphereBound.near hx hB) hr he hδ hδ'.le

end PrescribedLp.Uniform
