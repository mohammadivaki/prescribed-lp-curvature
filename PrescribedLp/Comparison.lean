import PrescribedLp.Symmetry
import PrescribedLp.SpectrumSpeed

/-! # Scaling and comparison for (3.2) -/

noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {q : ℝ} {v f w g s u : Ambient n → ℝ}

theorem speed_scale (hk : k ≤ n) (hk0 : k ≠ 0) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {a : ℝ} (ha : 0 < a) : speed k (fun i ↦ a * r i) = a * speed k r := by
  apply (pow_left_inj₀ (speed_pos hk (fun i ↦ mul_pos ha (hr i))).le
    (mul_pos ha (speed_pos hk hr)).le hk0).mp
  rw [speed_pow hk hk0 (fun i ↦ mul_pos ha (hr i)),curvature_scale,mul_pow,
    speed_pow hk hk0 hr,div_div_eq_mul_div]
  ring

/-- Comparison for two different data in (3.2). -/
theorem Auxiliary.scaled_le (hs : Auxiliary k q v f s) (hu : Auxiliary k q w g u)
    (hk0 : k ≠ 0) (hk : k ≤ n) (hq : 0 < q)
    (hv : Positive v) (hw : Positive w) (hf : Positive f)
    {a : ℝ} (ha : 0 < a)
    (hvw : ∀ x, ‖x‖ = 1 → v x ≤ a * w x)
    (hfg : ∀ x, ‖x‖ = 1 → g x * v x ≤ a ^ (q-1) * w x * f x)
    {x : Ambient n} (hx : ‖x‖ = 1) : s x ≤ a * u x := by
  obtain ⟨y,hy,hymax⟩ := sphere_max (f := fun z ↦ s z - a * u z)
    (fun z hz ↦ (hs.1.1 z hz).sub (continuousAt_const.mul (hu.1.1 z hz)))
  obtain ⟨r, hr, hp, he⟩ := hs.2.2 _ hy
  obtain ⟨b, hb, hp', he'⟩ := hu.2.2 _ hy
  have hb' : HasRadii y (fun z ↦ a * radiiForm u w y z) (fun i ↦ a * b i) := by
    simpa using hb.affine ha 0
  have hcmp : ∀ i, r i ≤ a * b i := by
    apply hr.mono hb'
    intro z hz ho
    have h₁ := hs.1.2 y z hy hz ho
    have h₂ : ContDiffAt ℝ 2 (fun t ↦ a * (u ∘ ChouWang.arc y z) t) 0 :=
      contDiffAt_const.mul (hu.1.2 y z hy hz ho)
    have h := ChouWang.second_deriv_nonpos_at_max hy hz ho hymax (h₁.sub h₂)
    change deriv (deriv (fun t ↦ (s ∘ ChouWang.arc y z) t - a * (u ∘ ChouWang.arc y z) t)) 0 ≤ 0 at h
    rw [second_sub h₁ h₂,deriv_const_mul_field',deriv_const_mul_field] at h
    unfold radiiForm
    linarith [hvw _ hy]
  have h := speed_mono hk hp hcmp
  rw [speed_scale hk hk0 hp' ha,he,he',← mul_div_assoc,div_le_div_iff₀ (hv _ hy) (hw _ hy)] at h
  have hpow : s y ^ q ≤ (a * u y)^q := by
    have hfg' := hfg _ hy
    rw [Real.rpow_sub_one ha.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha] at hfg'
    apply le_of_mul_le_mul_right _ (mul_pos (hf y hy) (hw y hy))
    rw [Real.mul_rpow ha.le (hu.2.1 y hy).le]
    linarith [mul_le_mul_of_nonneg_right hfg' (Real.rpow_pos_of_pos (hu.2.1 y hy) q).le]
  have ht := (Real.rpow_le_rpow_iff (hs.2.1 y hy).le (mul_pos ha (hu.2.1 y hy)).le hq).mp hpow
  exact sub_nonpos.mp ((hymax x hx).trans (sub_nonpos.mpr ht))

end PrescribedLp
