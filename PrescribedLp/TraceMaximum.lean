import PrescribedLp.TraceCommute
import PrescribedLp.GradientSpectrum

/-!
# The maximum of the trace in Proposition 2.3

We extend the frame at a point of maximum by parallel translation along
the great circles in the frame directions. We compare the speed with its
supporting linear function and commute the second derivatives.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Trace

open ChouWang PrescribedLp.Gradient

variable {n : ℕ}

theorem second_sum {A : Fin n → ℝ → ℝ} (ha : ∀ i, ContDiffAt ℝ 2 (A i) 0) :
    deriv (deriv (fun t => ∑ i, A i t)) 0 = ∑ i, deriv (deriv (A i)) 0 := by
  have he : deriv (fun t => ∑ i, A i t) =ᶠ[𝓝 0] fun t => ∑ i, deriv (A i) t := by
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ContDiffAt ℝ 2 (A i) t :=
      eventually_all.mpr fun i => (ha i).eventually (by simp)
    exact hh.mono fun _ h => deriv_fun_sum fun i _ => (h i).differentiableAt (by simp)
  rw [he.deriv_eq]
  exact deriv_fun_sum (A := fun i => deriv (A i)) fun i _ =>
    ((ha i).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem second_const_mul (c : ℝ) (f : ℝ → ℝ) :
    deriv (deriv (fun t => c * f t)) 0 = c * deriv (deriv f) 0 := by
  have he : deriv (fun t => c * f t) = fun t => c * deriv f t :=
    funext fun _ => deriv_const_mul_field c
  rw [he, deriv_const_mul_field]

theorem second_le_of_touch {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hle : ∀ᶠ t in 𝓝 0, f t ≤ g t) (he : f 0 = g 0) :
    deriv (deriv f) 0 ≤ deriv (deriv g) 0 := by
  have hmax : IsLocalMax (f - g) 0 := by
    filter_upwards [hle] with t ht
    simpa [he] using sub_nonpos.mpr ht
  have he' : deriv (f - g) =ᶠ[𝓝 0] deriv f - deriv g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t h1 h2
    exact deriv_sub (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  have hd := second_deriv_nonpos hmax (hf.sub hg).continuousAt
  rw [he'.deriv_eq, deriv_sub ((hf.derivWithin (m:=1) (by norm_num)).differentiableAt
    one_ne_zero) ((hg.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero)] at hd
  exact sub_nonpos.mp hd

variable {s F : Ambient n → ℝ} {x : Ambient n} {e : Fin n → Ambient n}

/-- Parallel translation along the great circle with initial velocity `e j`. -/
def frame (x : Ambient n) (e : Fin n → Ambient n) (j : Fin n) (t : ℝ) (i : Fin n) :=
  if i = j then velocity x (e j) t else e i

@[simp] theorem frame_zero (x : Ambient n) (e : Fin n → Ambient n) (j i : Fin n) :
    frame x e j 0 i = e i := by
  by_cases h : i = j <;> simp [frame, h]

theorem frame_reg (x : Ambient n) (e : Fin n → Ambient n) (j i : Fin n) :
    ContDiffAt ℝ 2 (fun t => frame x e j t i) 0 := by
  by_cases h : i = j
  · simp only [frame, ite_eq_left h, velocity]
    exact ((Real.contDiff_sin.neg.smul contDiff_const).add
      (Real.contDiff_cos.smul contDiff_const)).contDiffAt
  · simp only [frame, ite_eq_right h]
    exact contDiffAt_const

/-- The diagonal entries of the matrix of principal radii in the moving frame. -/
def component (s : Ambient n → ℝ) (x : Ambient n) (e : Fin n → Ambient n)
    (j i : Fin n) (t : ℝ) :=
  radiiForm s s (arc x (e j) t) (frame x e j t i)

@[simp] theorem component_zero (s : Ambient n → ℝ) (x : Ambient n)
    (e : Fin n → Ambient n) (j i : Fin n) :
    component s x e j i 0 = radiiForm s s x (e i) := by simp [component]

theorem along_reg {a : ℕ∞ω} (hs : ContDiffAt ℝ a s x) (v : Ambient n) :
    ContDiffAt ℝ a (s ∘ arc x v) 0 := by
  apply ContDiffAt.comp _ _ (contDiff_arc _ _).contDiffAt
  simpa using hs

theorem component_eq (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (e : Fin n → Ambient n) (j i : Fin n) :
    component s x e j i =ᶠ[𝓝 0] fun t =>
      fderiv ℝ (fderiv ℝ s) (arc x (e j) t) (frame x e j t i) (frame x e j t i) := by
  have hh : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 4 s (arc x (e j) t) := by
    apply (arc_deriv x (e j) 0).continuousAt.eventually
    simpa using hs.eventually (by simp)
  filter_upwards [hh] with t ht
  have h3 := ht.of_le (m := 3) (by norm_num)
  rw [component, radiiForm_eq ho h3, ← dir_pair_radii h3, dir_pair (ht.of_le (by norm_num))]

theorem component_reg (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (e : Fin n → Ambient n) (j i : Fin n) :
    ContDiffAt ℝ 2 (component s x e j i) 0 := by
  apply ContDiffAt.congr_of_eventuallyEq _ (component_eq ho hs e j i)
  have hc := (hs.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have h0 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ s)) (arc x (e j) 0) := by simpa using hc
  have hh := h0.comp 0 (contDiff_arc _ _).contDiffAt
  exact (hh.clm_apply (frame_reg x e j i)).clm_apply (frame_reg x e j i)

theorem component_ne (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (e : Fin n → Ambient n) {j i : Fin n} (h : i ≠ j) :
    component s x e j i =ᶠ[𝓝 0] dir (e i) (dir (e i) s) ∘ arc x (e j) := by
  refine (component_eq ho hs e j i).trans ?_
  have hh : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 4 s (arc x (e j) t) := by
    apply (arc_deriv x (e j) 0).continuousAt.eventually
    simpa using hs.eventually (by simp)
  filter_upwards [hh] with t ht
  simp only [frame, ite_eq_right h, Function.comp_apply, dir_pair (ht.of_le (by norm_num))]

theorem component_commute (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (e : Fin n → Ambient n) (j i : Fin n) :
    deriv (deriv (component s x e j i)) 0 - deriv (deriv (component s x e i j)) 0 =
      radiiForm s s x (e i) - radiiForm s s x (e j) := by
  by_cases h : i = j
  · simp [h]
  have h3 := hs.of_le (m := 3) (by norm_num)
  rw [(component_ne ho hs e h).deriv.deriv_eq, (component_ne ho hs e (Ne.symm h)).deriv.deriv_eq,
      commute ho hs, dir_pair_radii h3, dir_pair_radii h3, radiiForm_eq ho h3, radiiForm_eq ho h3]

theorem frame_tang (hx : ‖x‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0)
    (j : Fin n) (t : ℝ) (i : Fin n) :
    ⟪arc x (e j) t,frame x e j t i⟫ = 0 := by
  by_cases h : i = j
  · subst i
    simp only [frame, ite_true, arc, velocity, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      he.norm_eq_one, real_inner_comm x (e j), ht]
    ring
  · simp [frame, h, arc, inner_add_left, real_inner_smul_left, he.inner_eq_zero (Ne.symm h), ht]

theorem frame_orthonormal (hx : ‖x‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0)
    (j : Fin n) (t : ℝ) : Orthonormal ℝ (frame x e j t) := by
  have hh (i : Fin n) (h : i ≠ j) : ⟪velocity x (e j) t, e i⟫ = 0 := by
    simp [velocity, inner_add_left, real_inner_smul_left, he.inner_eq_zero (Ne.symm h), ht]
  rw [orthonormal_iff_ite]
  intro i l
  by_cases hi : i = j
  · subst i
    by_cases hl : l = j
    · subst l
      simp only [frame, ite_true, velocity, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx, he.norm_eq_one, real_inner_comm x (e j), ht]
      linarith only [Real.sin_sq_add_cos_sq t]
    · simp [frame, hl, Ne.symm hl, hh l hl]
  · by_cases hl : l = j
    · subst l
      simp [frame, hi, real_inner_comm (velocity x (e j) t) (e i), hh i hi]
    · simp only [frame, ite_eq_right hi, ite_eq_right hl]
      exact orthonormal_iff_ite.mp he i l

/-- At the maximum of the trace, the Laplacian of a diagonal component is
bounded above by n times that component minus the trace. -/
theorem component_bound (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x)
    (hmax : ∀ j t, ∑ i, component s x e j i t ≤ ∑ i, radiiForm s s x (e i))
    (i : Fin n) :
    ∑ j, deriv (deriv (component s x e j i)) 0 ≤
      n * radiiForm s s x (e i) - ∑ j, radiiForm s s x (e j) := by
  have hmax' : IsLocalMax (fun t => ∑ j, component s x e i j t) 0 :=
    Eventually.of_forall fun t => by simpa using hmax i t
  have hc : ContDiffAt ℝ 2 (fun t => ∑ j, component s x e i j t) 0 :=
    ContDiffAt.sum fun j _ => component_reg ho hs e i j
  have hdd := second_deriv_nonpos hmax' hc.continuousAt
  rw [second_sum (component_reg ho hs e i)] at hdd
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => component_commute ho hs e j i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith only [hsum, hdd]

/-- Comparison with the tangent hyperplane of the concave speed. -/
theorem laplace_bound_with_trace (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (hF : ContDiffAt ℝ 2 F x)
    (hmax : ∀ j t, ∑ i, component s x e j i t ≤ ∑ i, radiiForm s s x (e i))
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i * radiiForm s s x (e i) = F x)
    (hplane : ∀ j t, F (arc x (e j) t) ≤ ∑ i, w i * component s x e j i t) :
    ∑ j, deriv (deriv (F ∘ arc x (e j))) 0 ≤
      n * F x - (∑ i, w i) * ∑ i, radiiForm s s x (e i) := by
  have h1 (j : Fin n) : deriv (deriv (F ∘ arc x (e j))) 0 ≤
      ∑ i, w i * deriv (deriv (component s x e j i)) 0 := by
    have hc (i : Fin n) : ContDiffAt ℝ 2 (fun t => w i * component s x e j i t) 0 :=
      contDiffAt_const.mul (component_reg ho hs e j i)
    have hsum : ContDiffAt ℝ 2 (fun t => ∑ i, w i * component s x e j i t) 0 :=
      ContDiffAt.sum fun i _ => hc i
    have hh := second_le_of_touch (along_reg hF (e j)) hsum
      (Eventually.of_forall (hplane j)) (by simp [he])
    rw [second_sum (A := fun i t => w i * component s x e j i t) hc] at hh
    simpa only [second_const_mul] using hh
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j).trans ?_
  rw [Finset.sum_comm, ← he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum, mul_left_comm (n : ℝ), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (component_bound ho hs hmax i) (hw i)

theorem laplace_bound (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (hF : ContDiffAt ℝ 2 F x)
    (hmax : ∀ j t, ∑ i, component s x e j i t ≤ ∑ i, radiiForm s s x (e i))
    (hT : 0 ≤ ∑ i, radiiForm s s x (e i))
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i * radiiForm s s x (e i) = F x)
    (hplane : ∀ j t, F (arc x (e j) t) ≤ ∑ i, w i * component s x e j i t) :
    ∑ j, deriv (deriv (F ∘ arc x (e j))) 0 ≤ n * F x := by
  exact (laplace_bound_with_trace ho hs hF hmax hw he hplane).trans
    (sub_le_self _ (mul_nonneg (Finset.sum_nonneg fun i _ => hw i) hT))

end PrescribedLp.Trace
