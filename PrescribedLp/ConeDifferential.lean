import PrescribedLp.ConeEquation

/-! # Differentiating a supporting inequality along a great circle -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000

private theorem normalize_derivative {a b d a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (he : d - (a' * p * a ^ (p-1) * b + a ^ p * b') = 0) :
    d / (a ^ p * b) = p * a' / a + b' / b := by
  rw [Real.rpow_sub_one ha.ne' p] at he
  rw [sub_eq_zero.mp he]
  have hpos := Real.rpow_pos_of_pos ha p
  field_simp

theorem SpeedEquation.differentiate_unit (h : SpeedEquation F p b s) (hc : ConcaveSpeed F)
    (hw : UpperPlane F r w) (hF : F r = s x ^ p * b x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hx : ‖x‖ = 1) (hb : DifferentiableAt ℝ b x) (hb' : 0 < b x)
    (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0)
    {e : OrthonormalBasis (Fin n) ℝ (tang x)}
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) :
    ∑ i, (w i / F r) * ⟪fderiv ℝ (radii s) x u (e i),(e i : Ambient n)⟫ =
      p * fderiv ℝ s x u / s x + fderiv ℝ b x u / b x := by
  have hs := h.positive _ hx
  let g (i : Fin n) (t : ℝ) :=
    ⟪radii s (arc x u t) (transport x u (e i) t),transport x u (e i) t⟫
  have h₁ : HasDerivAt (fun t => ∑ i, w i * g i t)
      (∑ i, w i * ⟪fderiv ℝ (radii s) x u (e i),(e i : Ambient n)⟫) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (transport_entry_deriv ho (hh _ hx) u (e i) (e i)).const_mul _
  have h₂ := ((along_arc ((hh x hx).differentiableAt (by simp)) u).rpow_const
    (p := p) (Or.inl (by simpa using hs.ne'))).fun_mul (along_arc hb u)
  have h0 (i : Fin n) : g i 0 = r i := by
    simp only [g,arc_zero,transport_zero,← radiiForm_eq ho (hh _ hx)]
    exact principal_diagonal ho (hh _ hx) he i
  have hm : IsLocalMin (fun t => (∑ i, w i * g i t) -
      (s (arc x u t) ^ p * b (arc x u t))) 0 := by
    refine Eventually.of_forall fun t => ?_
    simp only [h0,hw.touch,hF,arc_zero,sub_self,sub_nonneg]
    have hy := norm_arc hx hu hxu t
    have htan (i) : ⟪x,(e i : Ambient n)⟫ = 0 := mem_tang.mp (e i).property
    have hd : Orthonormal ℝ (fun i => transport x u (e i) t) := by
      apply orthonormal_iff_ite.mpr
      intro i j
      rw [transport_inner hx hu hxu (htan i) (htan j)]
      exact e.inner_eq_ite i j
    simpa only [g,radiiForm_eq ho (hh _ hy)] using
      h.upper hc hw hy ho (hh _ hy) hd (fun i => transport_tangent hx hu hxu (htan i) t)
  have heq := hm.hasDerivAt_eq_zero (h₁.sub h₂)
  simp only [Function.comp_apply,arc_zero] at heq
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hF]
  exact normalize_derivative hs hb' heq

theorem SpeedEquation.differentiate (h : SpeedEquation F p b s) (hc : ConcaveSpeed F)
    (hw : UpperPlane F r w) (hF : F r = s x ^ p * b x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hx : ‖x‖ = 1) (hb : DifferentiableAt ℝ b x) (hb' : 0 < b x)
    (hxu : ⟪x,u⟫ = 0)
    {e : OrthonormalBasis (Fin n) ℝ (tang x)}
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) :
    ∑ i, (w i / F r) * ⟪fderiv ℝ (radii s) x u (e i),(e i : Ambient n)⟫ =
      p * fderiv ℝ s x u / s x + fderiv ℝ b x u / b x := by
  by_cases hu : u = 0
  · simp [hu]
  have hd := h.differentiate_unit hc hw hF ho hh hx hb hb'
    (norm_smul_inv_norm (𝕜 := ℝ) hu) (by rw [real_inner_smul_right,hxu,mul_zero]) he
  apply mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hu))
  simp only [map_smul,show ∀ (c : ℝ) (A : Ambient n →L[ℝ] Ambient n) v,
      (c • A) v = c • A v from fun _ _ _ => rfl,real_inner_smul_left,smul_eq_mul] at hd
  rw [Finset.mul_sum,mul_add]
  simp_rw [mul_left_comm ‖u‖⁻¹ (w _ / F r),← mul_div_assoc,mul_left_comm ‖u‖⁻¹ p]
  exact hd

end PrescribedLp
