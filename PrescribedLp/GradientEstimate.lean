import PrescribedLp.GradientTransport

/-! # The uniform gradient estimate, Lemma 2.2 -/

open Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient

variable {n k : ℕ} {x : Ambient n} {s f : Ambient n → ℝ} {p γ R M : ℝ}

theorem parameter_range (hk : 0 < k) (hp : p < k + 1)
    (hγ : γ < 2 * (p - 1) / k) :
    0 < p - 1 - k * γ / 2 ∧ γ ≤ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  replace hγ := (lt_div_iff₀ hk').mp hγ
  exact ⟨by linarith,le_of_mul_le_mul_right (by linarith) hk'⟩

/-- The orthogonal projection of the gradient of an ambient extension. -/
def sphericalGradient (s : Ambient n → ℝ) (x : Ambient n) :=
  gradient s x - ⟪gradient s x,x⟫ • x

theorem sphericalGradient_tangent (s : Ambient n → ℝ) (hx : ‖x‖ = 1) :
    ⟪x,sphericalGradient s x⟫ = 0 := by
  rw [real_inner_comm, sphericalGradient, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hx]
  ring

theorem sphericalGradient_pair (s : Ambient n → ℝ) {v : Ambient n} (hv : ⟪x,v⟫ = 0) :
    ⟪sphericalGradient s x,v⟫ = fderiv ℝ s x v := by
  rw [sphericalGradient,inner_sub_left,real_inner_smul_left,hv,mul_zero,
    sub_zero,inner_gradient_left]

theorem sphericalGradient_le (s : Ambient n → ℝ) (hx : ‖x‖ = 1) :
    ‖sphericalGradient s x‖ ≤ ‖fderiv ℝ s x‖ := by
  rcases (norm_nonneg (sphericalGradient s x)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ h
  rw [← sq,← real_inner_self_eq_norm_sq,sphericalGradient_pair _ (sphericalGradient_tangent _ hx)]
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs] using (fderiv ℝ s x).le_opNorm (sphericalGradient s x)

private theorem mixed_bound (hf : 0 < f x) (hM : ‖sphericalGradient f x‖ ≤ M * f x)
    {u : Ambient n} (hu : ⟪x,u⟫ = 0) :
    (fderiv ℝ f x u / f x) ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, abs_of_pos hf,div_le_iff₀ hf,mul_right_comm M,← sphericalGradient_pair f hu]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

/-- The estimate at the maximum of ζ. We take the principal frame only at x,
and differentiate the equation in the direction of the spherical gradient. -/
theorem estimate_at_point
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hk : k ≤ n) (hp : Prescribed k p f s)
    (hx : ‖x‖ = 1) (hf : DifferentiableAt ℝ f x) (hf' : 0 < f x)
    (hM : ‖sphericalGradient f x‖ ≤ M * f x)
    (ha : 0 < p - 1 - k * γ / 2) (hγ : 0 < γ) (hγ' : γ ≤ 2)
    (hmax : ∀ y, ‖y‖ = 1 → ‖gradient s y‖ ^ 2 / s y ^ γ ≤ ‖gradient s x‖ ^ 2 / s x ^ γ) :
    ‖gradient s x‖ ^ 2 ≤ beta p k γ M * s x ^ 2 := by
  have hs := hp.2.1 _ hx
  obtain ⟨r,hR,hr,_⟩ := hp.2.2.2 _ hx
  obtain ⟨e,he⟩ := principal_frame hx ho (hh _ hx) hR
  have hdf := differentiate_equation ho hh hk hp hx hf hf' (tangent_orth ho (hh _ hx) hx) hr he
  rw [tangential_deriv ho (hh _ hx) hx] at hdf
  have hA := norm_gradient_sq ho (hh _ hx) hx
  refine estimate_at_maximum (sq_nonneg _) hA (mixed_bound hf' hM (tangent_orth ho (hh _ hx) hx)) ha ?_
  refine weighted_trace hs hA (logWeight_nonneg hk hr) (logWeight_euler hk hr) hdf ?_
  intro i
  exact directional_inequality hγ hγ' ho (hh _ hx) hx hs (e.norm_eq_one i)
    (mem_tang.mp (e i).property) (he i) hmax

/-- Lemma 2.2, with R any upper bound for the support function. The ambient
gradient of the one-homogeneous extension has squared norm s² + |∇s|². -/
theorem lemma_2_2_tangent (hk : k ≤ n) (hk0 : 0 < k) (hpp : p < k + 1)
    (hγ : 0 < γ) (hγk : γ < 2 * (p - 1) / k)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hp : Prescribed k p f s) (hf : ∀ x, ‖x‖ = 1 → DifferentiableAt ℝ f x)
    (hf' : Positive f) (hM : ∀ x, ‖x‖ = 1 → ‖sphericalGradient f x‖ ≤ M * f x)
    (hR : ∀ x, ‖x‖ = 1 → s x ≤ R) :
    2 ≤ beta p k γ M ∧ ∀ x, ‖x‖ = 1 →
      ‖gradient s x‖ ^ 2 / s x ^ γ ≤ beta p k γ M * R ^ (2 - γ) := by
  obtain ⟨ha,hγ'⟩ := parameter_range hk0 hpp hγk
  refine ⟨beta_ge_two ha hγ, fun x hx => ?_⟩
  let K := Metric.sphere (0 : Ambient n) 1
  let z := fun y => ‖gradient s y‖ ^ 2 / s y ^ γ
  have hm (y) : y ∈ K ↔ ‖y‖ = 1 := by simp [K]
  have hc : ContinuousOn z K := by
    intro y hy
    have hh' := hh y ((hm y).mp hy)
    have hpos := hp.2.1 y ((hm y).mp hy)
    exact (((grad_reg hh').continuousAt.norm.pow 2).div
      (hh'.continuousAt.rpow_const (Or.inl hpos.ne')) (Real.rpow_pos_of_pos hpos γ).ne').continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨x,(hm x).mpr hx⟩ hc
  have hy' := (hm y).mp hy
  have he := estimate_at_point ho hh hk hp hy' (hf y hy') (hf' y hy') (hM y hy') ha hγ hγ'
    (fun w hw => hmax ((hm w).mpr hw))
  exact (hmax ((hm x).mpr hx)).trans (power_estimate (hp.2.1 _ hy') (hR y hy') ha hγ hγ' he)

theorem lemma_2_2_ambient (hk : k ≤ n) (hk0 : 0 < k) (hpp : p < k + 1)
    (hγ : 0 < γ) (hγk : γ < 2 * (p - 1) / k)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hp : Prescribed k p f s) (hf : ∀ x, ‖x‖ = 1 → DifferentiableAt ℝ f x)
    (hf' : Positive f) (hM : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ f x‖ ≤ M * f x)
    (hR : ∀ x, ‖x‖ = 1 → s x ≤ R) :
    2 ≤ beta p k γ M ∧ ∀ x, ‖x‖ = 1 →
      ‖gradient s x‖ ^ 2 / s x ^ γ ≤ beta p k γ M * R ^ (2 - γ) := by
  exact lemma_2_2_tangent hk hk0 hpp hγ hγk ho hh hp hf hf'
    (fun x hx => (sphericalGradient_le _ hx).trans (hM x hx)) hR

open ChouWang

/-- The extension of a function on the sphere homogeneous of degree one. -/
def extend (s : Ambient n → ℝ) (x : Ambient n) := ‖x‖ * s (‖x‖⁻¹ • x)

theorem extend_eq (s : Ambient n → ℝ) (hx : ‖x‖ = 1) : extend s x = s x := by
  simp [extend,hx]

theorem extend_homogeneous (s : Ambient n → ℝ) (t : ℝ) (ht : 0 < t) (y : Ambient n) :
    extend s (t • y) = t * extend s y := by
  rw [extend,extend,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_inv_rev,smul_smul,
    mul_assoc ‖y‖⁻¹,inv_mul_cancel₀ ht.ne',mul_one,mul_assoc]

theorem extend_regular {m : WithTop ℕ∞} (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ m s x) :
    ContDiffAt ℝ m (extend s) x := by
  have hn := (contDiffAt_id (𝕜 := ℝ) (n := m)).norm ℝ (show x ≠ 0 by intro h; simp [h] at hx)
  have he : ContDiffAt ℝ m (fun y : Ambient n => ‖y‖⁻¹ • y) x :=
    (hn.inv (by simp [hx])).smul contDiffAt_id
  exact hn.mul ((show ContDiffAt ℝ m s (‖x‖⁻¹ • x) by simpa [hx]).comp (f := fun z : Ambient n => ‖z‖⁻¹ • z) x he)

theorem extend_arc (s : Ambient n → ℝ) (hx : ‖x‖ = 1)
    {v : Ambient n} (hv : ‖v‖ = 1) (ho : ⟪x,v⟫ = 0) :
    extend s ∘ arc x v = s ∘ arc x v :=
  funext fun _ => extend_eq _ (norm_arc hx hv ho _)

theorem extend_prescribed (hp : Prescribed k p f s) : Prescribed k p f (extend s) := by
  refine ⟨⟨fun y hy => ?_, fun y v hy hv h => ?_⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hn := (continuousAt_id (x := y)).norm
    have hc : ContinuousAt (fun z : Ambient n => ‖z‖⁻¹ • z) y :=
      (hn.inv₀ (by simp [hy])).smul continuousAt_id
    exact hn.mul ((hp.1.1 _ (by simp [hy] : ‖‖y‖⁻¹ • y‖ = 1)).comp (f := fun z : Ambient n => ‖z‖⁻¹ • z) hc)
  · rw [extend_arc _ hy hv h]
    exact hp.1.2 y v hy hv h
  · rw [extend_eq _ hy]
    exact hp.2.1 y hy
  · rw [extend_eq _ (show ‖-y‖ = 1 by simpa),extend_eq _ hy]
    exact hp.2.2.1 y hy
  obtain ⟨r,hr,hr',he⟩ := hp.2.2.2 _ hy
  refine ⟨r, hr.congr ?_, hr', ?_⟩
  · intro v hv ho
    rw [radiiForm,radiiForm,extend_arc _ hy hv ho,extend_eq _ hy]
  · rwa [extend_eq _ hy]

theorem extend_tangential (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x) :
    tangential (extend s) x = sphericalGradient s x := by
  let v := tangential (extend s) x - sphericalGradient s x
  by_contra h
  have hn : v ≠ 0 := sub_ne_zero.mpr h
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hn
  have hs' := extend_regular hx hs
  have ho : ⟪x,w⟫ = 0 := by
    rw [show w = ‖v‖⁻¹ • (tangential (extend s) x - sphericalGradient s x) from rfl,
      real_inner_smul_right,inner_sub_right,tangent_orth (extend_homogeneous _) hs' hx,
      sphericalGradient_tangent _ hx,sub_self,mul_zero]
  have h1 := (along_arc (hs'.differentiableAt (by simp)) w).deriv
  rw [extend_arc _ hx hw ho, (along_arc (hs.differentiableAt (by simp)) w).deriv] at h1
  have hz : ⟪v,w⟫ = 0 := by
    rw [show v = tangential (extend s) x - sphericalGradient s x from rfl,
      inner_sub_left,sphericalGradient_pair _ ho,tangential,inner_sub_left,real_inner_smul_left,
      ho,mul_zero,sub_zero,inner_gradient_left,h1,sub_self]
  rw [show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_right] at hz
  exact hn ((inner_self_eq_zero (𝕜 := ℝ)).mp
    ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))))

/-- Lemma 2.2. The bounds m and C may be taken to be the minimum of f and
the C¹ norm of f, respectively. Neither extension has to be homogeneous. -/
theorem lemma_2_2 {m C : ℝ} (hk : k ≤ n) (hk0 : 0 < k) (hpp : p < k + 1)
    (hγ : 0 < γ) (hγk : γ < 2 * (p - 1) / k)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (hp : Prescribed k p f s) (hf : ∀ x, ‖x‖ = 1 → DifferentiableAt ℝ f x)
    (hm : 0 < m) (hmin : ∀ x, ‖x‖ = 1 → m ≤ f x)
    (hC : ∀ x, ‖x‖ = 1 → ‖sphericalGradient f x‖ ≤ C)
    (hR : ∀ x, ‖x‖ = 1 → s x ≤ R) :
    2 ≤ beta p k γ (C/m) ∧ ∀ x, ‖x‖ = 1 →
      (s x ^ 2 + ‖sphericalGradient s x‖ ^ 2) / s x ^ γ ≤ beta p k γ (C/m) * R ^ (2 - γ) := by
  have hf' : Positive f := fun y hy => hm.trans_le (hmin y hy)
  have hM (y) (hy : ‖y‖ = 1) : ‖sphericalGradient f y‖ ≤ C / m * f y := by
    refine (hC y hy).trans ?_
    have hC' : 0 ≤ C := (norm_nonneg _).trans (hC y hy)
    exact (div_mul_cancel₀ _ hm.ne').ge.trans
      (mul_le_mul_of_nonneg_left (hmin y hy) (div_nonneg hC' hm.le))
  have hs (y) (hy : ‖y‖ = 1) := extend_regular hy (hh _ hy)
  obtain ⟨hb,he⟩ := lemma_2_2_tangent hk hk0 hpp hγ hγk (extend_homogeneous _) hs
    (extend_prescribed hp) hf hf' hM (fun y hy => by rw [extend_eq _ hy]; exact hR _ hy)
  refine ⟨hb,fun y hy => ?_⟩
  have he' := he y hy
  rwa [norm_gradient_sq (extend_homogeneous _) (hs _ hy) hy,extend_tangential hy (hh _ hy),
    extend_eq _ hy] at he'

end PrescribedLp.Gradient

