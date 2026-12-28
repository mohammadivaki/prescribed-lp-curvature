import PrescribedLp.TraceDiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The right hand side of the equation at a maximum of the trace -/

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Trace

open ChouWang PrescribedLp.Gradient

theorem second_product {s b : ℝ → ℝ} (a : ℝ) (hs : ContDiffAt ℝ 2 s 0)
    (hb : ContDiffAt ℝ 2 b 0) (hp : 0 < s 0) (hq : 0 < b 0) :
    deriv (deriv (fun t => s t ^ a * b t)) 0 / (s 0 ^ a * b 0) =
      a * deriv (deriv s) 0 / s 0 + a * (a-1) * (deriv s 0)^2 / (s 0)^2 +
      2*a*(deriv s 0 * (deriv b 0 / b 0)) / s 0 + deriv (deriv b) 0 / b 0 := by
  have he : deriv (fun t => s t ^ a * b t) =ᶠ[𝓝 0] fun t =>
      deriv s t * a * s t ^ (a-1) * b t + s t ^ a * deriv b t := by
    filter_upwards [hs.eventually (by simp), hb.eventually (by simp),
      hs.continuousAt.eventually_ne hp.ne'] with t ht ht' hn
    exact ((((ht.differentiableAt (by simp)).hasDerivAt.rpow_const (p := a)
      (.inl hn)).mul (ht'.differentiableAt (by simp)).hasDerivAt)).deriv
  have ds := (hs.differentiableAt (by simp)).hasDerivAt
  have db := (hb.differentiableAt (by simp)).hasDerivAt
  have ds' := ((hs.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have db' := ((hb.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have h := ((((ds'.mul_const a).fun_mul
    (ds.rpow_const (p := a-1) (.inl hp.ne'))).fun_mul db).fun_add
      ((ds.rpow_const (p := a) (.inl hp.ne')).fun_mul db')).deriv
  rw [he.deriv_eq, h, Real.rpow_sub_one hp.ne' (a-1), Real.rpow_sub_one hp.ne' a]
  have ha := Real.rpow_pos_of_pos hp a
  field_simp
  ring

variable {n k : ℕ} {a p C : ℝ} {x : Ambient n} {s b f : Ambient n → ℝ}

def first (s : Ambient n → ℝ) (x v : Ambient n) := deriv (s ∘ arc x v) 0

def second (s : Ambient n → ℝ) (x v : Ambient n) := deriv (deriv (s ∘ arc x v)) 0

theorem second_direction (a : ℝ) (hs : ContDiffAt ℝ 2 s x) (hb : ContDiffAt ℝ 2 b x)
    (hp : 0 < s x) (hq : 0 < b x) (v : Ambient n) :
    second (fun y => s y ^ a * b y) x v / (s x ^ a * b x) =
      a * second s x v / s x + a*(a-1)*(first s x v)^2 / (s x)^2 +
      2*a*(first s x v * (first b x v / b x)) / s x + second b x v / b x := by
  simpa only [Function.comp_def, arc_zero, first, second] using
    second_product a (along_reg hs v) (along_reg hb v) (by simpa) (by simpa)

theorem grad_sq (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    ∑ i, (first s x (e i))^2 = ‖tangential s x‖^2 := by
  rw [← parseval_tangent e (mem_tang.mpr (tangent_orth ho hs hx))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [first, (along_arc (hs.differentiableAt (by simp)) (e i : Ambient n)).deriv,
    real_inner_comm _ (e i : Ambient n), tangential, inner_sub_left,
    real_inner_smul_left, mem_tang.mp (e i).prop, mul_zero, sub_zero, inner_gradient_left]

/-- Bounds for the first two spherical derivatives of the normalized datum. -/
def DataBound (b : Ambient n → ℝ) (C : ℝ) :=
  ∀ x, ‖x‖ = 1 → ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 →
    |first b x v / b x| ≤ C ∧ -C ≤ second b x v / b x

def mixed (s b : Ambient n → ℝ) (x : Ambient n)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) :=
  ∑ i, first s x (e i) * (first b x (e i) / b x)

theorem mixed_bound (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hb : DataBound b C)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    (mixed s b x e)^2 ≤ (n * C)^2 * ‖tangential s x‖^2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => first s x (e i))
    (fun i => first b x (e i) / b x)).trans ?_
  rw [grad_sq hx ho hs, mul_comm, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑ _ : Fin n, C^2 := Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((hb _ hx (e i) (e.norm_eq_one i) (mem_tang.mp (e i).prop)).1.trans (le_abs_self C))
    _ = n * C^2 := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
      (sq_nonneg _)

theorem sum_second (a : ℝ) (hx : ‖x‖ = 1)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hb : ContDiffAt ℝ 2 b x)
    (hp : 0 < s x) (hq : 0 < b x) {r : Fin n → ℝ} (hr : HasRadii x (radiiForm s s x) r)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    (∑ i, second (fun y => s y ^ a * b y) x (e i)) / (s x ^ a * b x) =
      a * (total s x / s x - n) + a*(a-1)*‖tangential s x‖^2 / (s x)^2 +
      2*a*mixed s b x e / s x + ∑ i, second b x (e i) / b x := by
  have ht : ∑ i, second s x (e i) = total s x - n * s x := by
    have hh := total_eq_frame (e := fun i => (e i : Ambient n)) hx ho hs hr
      (e.orthonormal.comp_linearIsometry (tang x).subtypeₗᵢ) (fun i => mem_tang.mp (e i).prop)
    simp only [radiiForm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hh
    exact eq_sub_of_add_eq hh
  rw [Finset.sum_div]
  simp_rw [second_direction a (hs.of_le (by norm_num)) hb hp hq]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    mixed, grad_sq hx ho hs, ht]
  field_simp

theorem datum_reg (hk : k ≤ n) (hf : Positive f) (hf2 : ContDiffAt ℝ 2 f x)
    (hx : ‖x‖ = 1) : ContDiffAt ℝ 2 (rootDatum k f) x := by
  exact (contDiffAt_const.mul hf2).rpow contDiffAt_const ((mul_pos (choose_pos hk) (hf _ hx)).ne')

/-- The trace inequality required at one maximum point. -/
def TraceAtMaximum (k : ℕ) (p : ℝ) (s f : Ambient n → ℝ) : Prop :=
  ∃ x, ‖x‖ = 1 ∧ (∀ y, ‖y‖ = 1 → total s y ≤ total s x) ∧
    ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      ∑ i, second (rhs k p s f) x (b i) ≤ n * rhs k p s f x

theorem trace_at_max_smooth (hk0 : 0 < k) (hk : k ≤ n) (hf : Positive f)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) (h : Prescribed k p f s)
    (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) : TraceAtMaximum k p s f := by
  obtain ⟨x,hx,hmax⟩ := exists_max_total (s:=s) fun y hy => (hs y hy).of_le (by norm_num)
  have hF : ContDiffAt ℝ 2 (rhs k p s f) x :=
    (((hs _ hx).of_le (m:=2) (by norm_num)).rpow contDiffAt_const (h.2.1 _ hx).ne').mul
      (datum_reg hk hf (hf2 _ hx) hx)
  exact ⟨x,hx,hmax,prescribed_laplace hk0 hk hf ho hs h hx hmax hF⟩

/-- Proposition 2.3, the pointwise bound at a maximum of Δs + n s. -/
theorem prescribed_estimate (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hf : Positive f)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y) (h : Prescribed k p f s)
    (hx : ‖x‖ = 1) (hlap : ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      ∑ i, second (rhs k p s f) x (b i) ≤ n * rhs k p s f x)
    (hf2 : ContDiffAt ℝ 2 f x) (hb : DataBound (rootDatum k f) C) :
    total s x ≤ coefficient n ((p-1)/k) (n*C) * s x + 2 * ‖tangential s x‖^2 / s x := by
  have ha := div_pos (sub_pos.mpr hp) (Nat.cast_pos (α:=ℝ) |>.mpr hk0)
  have h3 := hs _ hx
  have hsp := h.2.1 _ hx
  have hbp := rootDatum_positive hk hf _ hx
  have hbr := datum_reg hk hf hf2 hx
  obtain ⟨e,he⟩ := hlap
  obtain ⟨r, hr, _⟩ := h.2.2.2 _ hx
  have hΔ := sum_second ((p-1)/k) hx ho h3 hbr hsp hbp hr e
  have hE : -(n*C) ≤ ∑ i, second (rootDatum k f) x (e i) / rootDatum k f x := by
    calc
      _ = ∑ _ : Fin n, -C := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hb _ hx (e i) (e.norm_eq_one i) (mem_tang.mp (e i).prop)).2
  apply estimate_at_maximum ha hsp (sq_nonneg _) (mixed_bound hx ho h3 hb e) hE
  rw [← hΔ, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hsp _) hbp)]
  exact he

end PrescribedLp.Trace
