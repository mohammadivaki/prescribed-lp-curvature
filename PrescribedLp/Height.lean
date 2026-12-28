import PrescribedLp.Normalization

/-! # Extrema in (2.2) and the height estimates in Proposition 3.1 -/

noncomputable section
namespace PrescribedLp
open ChouWang Metric
open scoped InnerProductSpace Topology

variable {n k : ℕ} {p q : ℝ} {f s v u : Ambient n → ℝ} {x : Ambient n}

theorem sphere_max (h : ∀ x, ‖x‖ = 1 → ContinuousAt f x) :
    ∃ x, ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → f y ≤ f x := by
  have he : (sphere (0 : Ambient n) 1).Nonempty := by
    refine ⟨EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ), ?_⟩
    simp
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn he
    (f := f) fun y hy => (h y (by simpa [Metric.mem_sphere] using hy)).continuousWithinAt
  exact ⟨x,by simpa [Metric.mem_sphere] using hx,fun y hy => hm (by simpa [Metric.mem_sphere])⟩

theorem sphere_min (h : ∀ x, ‖x‖ = 1 → ContinuousAt f x) :
    ∃ x, ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → f x ≤ f y := by
  obtain ⟨x,hx,hm⟩ := sphere_max (f := fun x => -f x) (fun x hx => (h x hx).neg)
  exact ⟨x,hx,fun y hy => neg_le_neg_iff.mp (hm y hy)⟩

theorem radii_le_at_max {r : Fin n → ℝ} (hx : ‖x‖ = 1) (hs : Regular s)
    (hr : HasRadii x (radiiForm s v x) r) (hmax : ∀ y, ‖y‖ = 1 → s y ≤ s x) :
    ∀ i, r i ≤ v x := by
  apply hr.mono (HasRadii.const hx (v x))
  intro e he ho
  exact add_le_of_nonpos_left
    (second_deriv_nonpos_at_max hx he ho hmax (hs.2 x e hx he ho))

theorem le_radii_at_min {r : Fin n → ℝ} (hx : ‖x‖ = 1) (hs : Regular s)
    (hr : HasRadii x (radiiForm s v x) r) (hmin : ∀ y, ‖y‖ = 1 → s x ≤ s y) :
    ∀ i, v x ≤ r i := by
  apply (HasRadii.const hx (v x)).mono hr
  intro e he ho
  exact le_add_of_nonneg_left
    (second_deriv_nonneg_at_min hx he ho hmin (hs.2 x e hx he ho))

theorem scale_power {a : ℝ} (ha : 0 < a) (k : ℕ) (p : ℝ) :
    a ^ ((k:ℝ) + 1 - p) = a ^ k / a ^ (p-1) := by
  rw [show (k:ℝ)+1-p = (k:ℝ)-(p-1) by ring, Real.rpow_sub ha, Real.rpow_natCast]

/-- First inequality in (2.2), with the positive exponent k+1-p. -/
theorem Prescribed.max_bound (hs : Prescribed k p f s) (hf : Positive f)
    (hx : ‖x‖ = 1) (hm : ∀ y, ‖y‖ = 1 → s y ≤ s x) :
    (n.choose k : ℝ) * f x ≤ s x ^ ((k : ℝ)+1-p) := by
  obtain ⟨r, hr, hp, he⟩ := hs.2.2.2 _ hx
  have ho := hs.2.1 x hx
  have ht := Real.rpow_pos_of_pos ho (p-1)
  have hc := curvature_anti k hp (radii_le_at_max hx hs.1 hr hm)
  rw [curvature_const] at hc
  have hl := (mul_le_mul_of_nonneg_left hc (mul_pos (hf x hx) ht).le).trans he.le
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos ho k), one_mul] at hl
  rw [scale_power ho, le_div_iff₀ ht]
  linarith only [hl]

/-- Second inequality in (2.2). -/
theorem Prescribed.min_bound (hs : Prescribed k p f s) (hf : Positive f)
    (hx : ‖x‖ = 1) (hm : ∀ y, ‖y‖ = 1 → s x ≤ s y) :
    s x ^ ((k : ℝ)+1-p) ≤ (n.choose k : ℝ) * f x := by
  obtain ⟨r, hr, _, he⟩ := hs.2.2.2 _ hx
  have ho := hs.2.1 x hx
  have ht := Real.rpow_pos_of_pos ho (p-1)
  have hc := curvature_anti k (fun _ => ho) (le_radii_at_min hx hs.1 hr hm)
  rw [curvature_const] at hc
  have hl := he.ge.trans (mul_le_mul_of_nonneg_left hc (mul_pos (hf x hx) ht).le)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos ho k), one_mul] at hl
  rw [scale_power ho, div_le_iff₀ ht]
  linarith only [hl]

theorem Auxiliary.height (hs : Auxiliary k q v f s) (hk0 : k ≠ 0) (hk : k ≤ n)
    (hq : 0 < q) {a b d D : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hv : ∀ x, ‖x‖ = 1 → v x ∈ Set.Icc a b)
    (hf : ∀ x, ‖x‖ = 1 → f x ∈ Set.Icc d D) (hx : ‖x‖ = 1) :
    (a^2 / D) ^ q⁻¹ ≤ s x ∧ s x ≤ (b^2 / d) ^ q⁻¹ := by
  obtain ⟨y,hy,hmin⟩ := sphere_min hs.1.1
  obtain ⟨z,hz,hmax⟩ := sphere_max hs.1.1
  have hD := hd.trans_le (hf x hx).1 |>.trans_le (hf x hx).2
  constructor
  · apply le_trans _ (hmin x hx)
    have hsy := hs.2.1 y hy
    have hvy := ha.trans_le (hv y hy).1
    obtain ⟨r,hR,_,he⟩ := hs.2.2 y hy
    have h := speed_mono hk (fun _ => hvy) (le_radii_at_min hy hs.1 hR hmin)
    rw [speed_const hk hk0 hvy,he,le_div_iff₀ hvy] at h
    rw [Real.rpow_inv_le_iff_of_pos (by positivity) hsy.le hq,div_le_iff₀ hD, sq]
    exact (mul_self_le_mul_self ha.le (hv y hy).1).trans
      (h.trans (mul_le_mul_of_nonneg_left (hf y hy).2 (Real.rpow_pos_of_pos hsy _).le))
  · apply le_trans (hmax x hx)
    have hsz := hs.2.1 z hz
    have hvz := ha.trans_le (hv z hz).1
    obtain ⟨r,hR,hp,he⟩ := hs.2.2 z hz
    have h := speed_mono hk hp (radii_le_at_max hz hs.1 hR hmax)
    rw [speed_const hk hk0 hvz, he, div_le_iff₀ hvz] at h
    rw [Real.le_rpow_inv_iff_of_pos hsz.le (by positivity) hq, le_div_iff₀ hd, sq]
    exact (mul_le_mul_of_nonneg_left (hf z hz).1 (Real.rpow_pos_of_pos hsz _).le).trans
      (h.trans (mul_self_le_mul_self hvz.le (hv z hz).2))

theorem second_sub {g h : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0) :
    deriv (deriv (fun t => g t - h t)) 0 = deriv (deriv g) 0 - deriv (deriv h) 0 := by
  have hd : deriv (fun t => g t - h t) =ᶠ[𝓝 0] fun t => deriv g t - deriv h t := by
    filter_upwards [hg.eventually (by norm_num), hh.eventually (by norm_num)] with t h₁ h₂
    exact deriv_fun_sub (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))
  rw [hd.deriv_eq]
  exact deriv_fun_sub ((hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
    ((hh.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)

/-- Comparison in Theorem 3.3. The second derivative test suffices at the
maximum of the difference since the zeroth order term is strictly increasing. -/
theorem Auxiliary.le (hs : Auxiliary k q v f s) (hu : Auxiliary k q v f u)
    (hk : k ≤ n) (hq : 0 < q) (hv : Positive v) (hf : Positive f)
    (hx : ‖x‖ = 1) : s x ≤ u x := by
  obtain ⟨y,hy,hymax⟩ := sphere_max (f := fun z => s z - u z)
    (fun z hz => (hs.1.1 z hz).sub (hu.1.1 z hz))
  obtain ⟨a,ha,hpa,he⟩ := hs.2.2 _ hy
  obtain ⟨b,hb,_,he'⟩ := hu.2.2 _ hy
  have hab : ∀ i, a i ≤ b i := by
    apply ha.mono hb
    intro z hz ho
    have h1 := hs.1.2 y z hy hz ho
    have h2 := hu.1.2 y z hy hz ho
    have h := second_deriv_nonpos_at_max hy hz ho hymax (h1.sub h2)
    change deriv (deriv (fun t => (s ∘ arc y z) t - (u ∘ arc y z) t)) 0 ≤ 0 at h
    rw [second_sub h1 h2] at h
    exact add_le_add_left (sub_nonpos.mp h) _
  have h := speed_mono hk hpa hab
  rw [he, he', div_le_div_iff_of_pos_right (hv y hy), mul_le_mul_iff_left₀ (hf y hy),
    Real.rpow_le_rpow_iff (hs.2.1 y hy).le (hu.2.1 y hy).le hq] at h
  exact sub_nonpos.mp ((hymax x hx).trans (sub_nonpos.mpr h))

theorem Auxiliary.unique (hs : Auxiliary k q v f s) (hu : Auxiliary k q v f u)
    (hk : k ≤ n) (hq : 0 < q) (hv : Positive v) (hf : Positive f) :
    ∀ x, ‖x‖ = 1 → s x = u x := fun _ hx =>
  le_antisymm (hs.le hu hk hq hv hf hx) (hu.le hs hk hq hv hf hx)

end PrescribedLp
