import PrescribedLp.TraceProduct
import PrescribedLp.Maclaurin
import PrescribedLp.GradientEstimate

/-! # The uniform estimates of Proposition 2.3 -/

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Trace

open ChouWang PrescribedLp.Gradient

variable {n k : ℕ} {a p C γ β m M : ℝ} {x : Ambient n} {s b f : Ambient n → ℝ}

/-- The bounds involve only the datum and its derivatives of orders one and two. -/
theorem exists_dataBound (hb : Positive b) (hb2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 b x) :
    ∃ C, 0 < C ∧ DataBound b C := by
  let g (x : Ambient n) := (‖fderiv ℝ (fderiv ℝ b) x‖ + ‖fderiv ℝ b x‖) / b x
  have hc (x : Ambient n) (hx : ‖x‖ = 1) : ContinuousAt g x := by
    have h1 := (hb2 x hx).fderiv_right (m := 1) (by norm_num)
    exact (((h1.fderiv_right (m := 0) (by norm_num)).continuousAt.norm).add
      h1.continuousAt.norm).div (hb2 x hx).continuousAt (hb x hx).ne'
  obtain ⟨y,hy,hm⟩ := sphere_max hc
  refine ⟨max 1 (g y), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx v hv _
  have hC := (hm _ hx).trans (le_max_right 1 _)
  have he (u : Ambient n) (hu : ‖u‖ = 1) : |fderiv ℝ b x u| ≤ ‖fderiv ℝ b x‖ := by
    simpa [Real.norm_eq_abs, hu] using (fderiv ℝ b x).le_opNorm u
  have he' : |fderiv ℝ (fderiv ℝ b) x v v| ≤ ‖fderiv ℝ (fderiv ℝ b) x‖ := by
    have h1 := (fderiv ℝ (fderiv ℝ b) x v).le_opNorm v
    have h2 := (fderiv ℝ (fderiv ℝ b) x).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at h1
    rw [hv, mul_one] at h2
    exact h1.trans h2
  constructor
  · rw [first, (along_arc ((hb2 x hx).differentiableAt (by simp)) v).deriv,
      abs_div, abs_of_pos (hb x hx)]
    exact (div_le_div_of_nonneg_right ((he _ hv).trans
      (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (fderiv ℝ b) x)))) (hb x hx).le).trans hC
  · apply neg_le.mp
    refine (neg_le_abs _).trans (le_trans ?_ hC)
    rw [second, arc_second (hb2 _ hx), dir_pair (hb2 _ hx), dir, abs_div, abs_of_pos (hb x hx)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add he' (he _ hx))) (hb x hx).le

/-- The uniform lower bound for s. -/
def supportLower (n k : ℕ) (p γ m C L : ℝ) :=
  lower n ((n.choose k : ℝ)*m) ((k:ℝ)+1-p) (coefficient n ((p-1)/k) (n*C))
    (beta p k γ L) γ

def supportUpper (n k : ℕ) (p γ M C L : ℝ) :=
  upper n ((n.choose k : ℝ)*M) ((k:ℝ)+1-p) (coefficient n ((p-1)/k) (n*C))
    (beta p k γ L) γ

def traceUpper (n k : ℕ) (p γ M C L : ℝ) :=
  upperTrace n ((n.choose k : ℝ)*M) ((k:ℝ)+1-p) (coefficient n ((p-1)/k) (n*C))
    (beta p k γ L) γ

variable {L : ℝ}

/-- The bounds on s and on the trace. All constants are independent of the solution. -/
theorem prescribed_bounds (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγk : γ < 2*(p-1)/k)
    (hm : 0 < m) (hf : ∀ x, ‖x‖ = 1 → m ≤ f x ∧ f x ≤ M)
    (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x)
    (hC : 0 ≤ C) (hb : DataBound (rootDatum k f) C)
    (hL : ∀ x, ‖x‖ = 1 → ‖sphericalGradient f x‖ ≤ L * f x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y) (h : Prescribed k p f s)
    (ht : TraceAtMaximum k p s f) :
    ∀ x, ‖x‖ = 1 →
      supportLower n k p γ m C L ≤ s x ∧ s x ≤ supportUpper n k p γ M C L ∧
      total s x ≤ traceUpper n k p γ M C L := by
  have hf' : Positive f := fun x hx => hm.trans_le (hf _ hx).1
  obtain ⟨y,hy,hmax,hlap⟩ := ht
  obtain ⟨u,hu,hmin⟩ := sphere_min h.1.1
  obtain ⟨v,hv,hmax'⟩ := sphere_max h.1.1
  have htr := prescribed_estimate hk0 hk hp hf' ho hs h hy hlap (hf2 _ hy) hb
  have hcw := lemma_2_1 (h.radiusBounds (hk0.trans_le hk) (L := total s y)
    fun w hw _ hr => (total_eq hw ho (hs _ hw) hr).symm.le.trans (hmax _ hw))
    h.1.1 h.2.2.1 hu hv (h.2.1 _ hu) hmin hmax'
  obtain ⟨hβ,hg⟩ := lemma_2_2_tangent hk hk0 hpp hγ hγk ho hs h
    (fun z hz => (hf2 _ hz).differentiableAt (by simp)) hf' hL hmax'
  have hg' := hg _ hy
  rw [norm_gradient_sq ho (hs _ hy) hy] at hg'
  have hc := choose_pos hk
  have h1 := (mul_le_mul_of_nonneg_left (hf _ hv).1 hc.le).trans (h.max_bound hf' hv hmax')
  have h2 := (h.min_bound hf' hu hmin).trans (mul_le_mul_of_nonneg_left (hf _ hu).2 hc.le)
  have ha := div_pos (sub_pos.mpr hp) (Nat.cast_pos (α:=ℝ) |>.mpr hk0)
  have hcoeff := coefficient_nonneg n ha (mul_nonneg (Nat.cast_nonneg n) hC)
  obtain ⟨hl,hu',ht⟩ := bounds (h.2.1 _ hu) (hmin _ hy) (hmax' _ hy) hcoeff
    ((by norm_num : (0:ℝ) ≤ 2).trans hβ) hγ hγ' (sub_pos.mpr hpp) (mul_pos hc hm)
    h1 h2 hcw hg' htr
  exact fun z hz => ⟨hl.trans (hmin _ hz), (hmax' _ hz).trans hu', (hmax _ hz).trans ht⟩

/-- The C² bound on s and the lower bound on ∇²s + s g. Here the norm of the
spherical Hessian is estimated on all unit tangent vectors. -/
def HomogeneousEstimates (s : Ambient n → ℝ) (A : ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 → 1/A ≤ s x ∧ s x ≤ A ∧ ‖tangential s x‖ ≤ A ∧
    ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 →
      1/A ≤ radiiForm s s x v ∧ radiiForm s s x v ≤ A ∧ |second s x v| ≤ A

theorem gradient_upper {U : ℝ} (hU : 0 < U) (hβ : 0 < β) (hγ : 0 < γ)
    (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hp : 0 < s x) (hu : s x ≤ U)
    (hg : ‖gradient s x‖^2 / (s x)^γ ≤ β * U^(2-γ)) :
    ‖tangential s x‖ ≤ Real.sqrt β * U := by
  have hh := ((div_le_iff₀ (Real.rpow_pos_of_pos hp γ)).mp hg).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hu hγ.le) (by positivity))
  rw [norm_gradient_sq ho hs hx, mul_assoc, ← Real.rpow_add hU, sub_add_cancel,
    Real.rpow_two] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hβ.le]
  linarith only [hh,sq_nonneg (s x)]

theorem estimates_of_bounds {A U T d : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β) (hγ : 0 < γ)
    (haA : 1/a ≤ A) (hdA : 1/d ≤ A) (hUA : U ≤ A) (hTA : T ≤ A)
    (hGA : Real.sqrt β * U ≤ A) (hn : 0 < n)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y) (h : Prescribed k p f s)
    (hB : ∀ y, ‖y‖ = 1 → a ≤ s y ∧ s y ≤ U ∧ total s y ≤ T)
    (hg : ∀ y, ‖y‖ = 1 → ‖gradient s y‖^2 / (s y)^γ ≤ β * U^(2-γ))
    (hr : ∀ y, ‖y‖ = 1 → ∀ r, HasRadii y (radiiForm s s y) r → (∀ i, r i ≤ T) →
      ∀ i, d ≤ r i) : HomogeneousEstimates s A := by
  intro y hy
  obtain ⟨hl,hu,ht⟩ := hB _ hy
  have hsp := ha.trans_le hl
  have hsu := hu.trans hUA
  refine ⟨((div_le_iff₀ hA).mpr ((div_le_iff₀ ha).mp haA |>.trans_eq (mul_comm _ _))).trans hl, hsu, ?_, ?_⟩
  · exact (gradient_upper (hsp.trans_le hu) hβ hγ hy ho (hs _ hy) hsp hu (hg _ hy)).trans hGA
  intro v hv htang
  obtain ⟨r,hR,hp,_⟩ := h.2.2.2 _ hy
  rw [total_eq hy ho (hs _ hy) hR] at ht
  have hupper (i : Fin n) : r i ≤ T :=
    (Finset.single_le_sum (f:=r) (fun j _ => (hp j).le) (Finset.mem_univ i)).trans ht
  have hτ := (hr _ hy _ hR hupper _).trans (hR.first_le hn hy hv htang)
  have hτ' := (hR.le_trace hn (fun i => (hp i).le) hv htang).trans (ht.trans hTA)
  refine ⟨((div_le_iff₀ hA).mpr ((div_le_iff₀ hd).mp hdA |>.trans_eq (mul_comm _ _))).trans hτ, hτ', ?_⟩
  unfold radiiForm at hτ hτ'
  unfold second
  exact abs_le.mpr ⟨by linarith only [hτ, hd, hsu], by linarith only [hτ', hsp]⟩

/-- Proposition 2.3 for families of data with common positive lower bound,
upper bound, and first and second derivative bounds. -/
theorem proposition_2_3_homogeneous (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγk : γ < 2*(p-1)/k)
    (hm : 0 < m) (hM : 0 < M) (hC : 0 ≤ C) (L : ℝ) :
    ∃ A, 0 < A ∧ ∀ f s : Ambient n → ℝ,
      (∀ x, ‖x‖ = 1 → m ≤ f x ∧ f x ≤ M) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) →
      DataBound (rootDatum k f) C →
      (∀ x, ‖x‖ = 1 → ‖sphericalGradient f x‖ ≤ L * f x) →
      (∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y) →
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y) →
      Prescribed k p f s → TraceAtMaximum k p s f → HomogeneousEstimates s A := by
  let a := supportLower n k p γ m C L
  let U := supportUpper n k p γ M C L
  let T := traceUpper n k p γ M C L
  let d := (a ^ ((p-1) / (k:ℝ)) * ((n.choose k : ℝ) * m) ^ (k : ℝ)⁻¹) ^ n / T ^ (n-1)
  let B := beta p k γ L
  have hc := choose_pos hk
  have hB : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le
    (beta_ge_two (parameter_range hk0 hpp hγk).1 hγ)
  have he := div_pos (sub_pos.mpr hp) (Nat.cast_pos (α:=ℝ) |>.mpr hk0)
  have ha : 0 < a := lower_pos n _ _ _ _ (mul_pos hc hm)
  have hU : 0 < U := upper_pos n _ _ _ _ (mul_pos hc hM)
  have hT : 0 < T := upperTrace_pos n _ _
    (coefficient_nonneg n he (mul_nonneg (Nat.cast_nonneg n) hC)) hB (mul_pos hc hM)
  have hd : 0 < d := by unfold d; positivity
  let A := max (max (max U T) (Real.sqrt B * U)) (max (1/a) (1/d))
  have hA : 0 < A := hU.trans_le (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  refine ⟨A, hA, ?_⟩
  intro f s hf hf2 hb hL ho hs h ht
  have hf' : Positive f := fun y hy => hm.trans_le (hf _ hy).1
  have hbounds := prescribed_bounds hk0 hk hp hpp hγ hγ' hγk hm hf hf2 hC hb hL ho hs h ht
  have hg := lemma_2_2_tangent hk hk0 hpp hγ hγk ho hs h
    (fun z hz => (hf2 _ hz).differentiableAt (by simp)) hf' hL (R := U)
    (fun z hz => (hbounds _ hz).2.1)
  refine estimates_of_bounds (T := T) hA ha hd hB hγ ?_ ?_ ?_ ?_ ?_
    (hk0.trans_le hk) ho hs h hbounds hg.2 ?_
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)
  · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  · exact le_max_of_le_left (le_max_right _ _)
  · intro y hy r hr hu
    exact h.radii_lower_bound hk0.ne' hk hp hf' hy hr hu ha hm
      (hbounds _ hy).1 (hf _ hy).1

/-- Intrinsic formulation for arbitrary ambient extensions. -/
def Estimates (s : Ambient n → ℝ) (A : ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 → 1/A ≤ s x ∧ s x ≤ A ∧ ‖sphericalGradient s x‖ ≤ A ∧
    ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 →
      1/A ≤ radiiForm s s x v ∧ radiiForm s s x v ≤ A ∧ |second s x v| ≤ A

theorem estimates_of_extend {A : ℝ} (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (he : HomogeneousEstimates (extend s) A) : Estimates s A := by
  intro x hx
  obtain ⟨hl,hu,hg,hτ⟩ := he x hx
  rw [extend_eq _ hx] at hl hu
  rw [extend_tangential hx ((hs _ hx).of_le (by norm_num))] at hg
  refine ⟨hl,hu,hg,fun v hv ht => ?_⟩
  simpa only [radiiForm, second, extend_arc _ hx hv ht, extend_eq _ hx] using hτ v hv ht

/-- Proposition 2.3 with the bounds on the datum obtained by compactness. -/
theorem proposition_2_3 (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hf : Positive f) (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) :
    ∃ A, 0 < A ∧ ∀ s : Ambient n → ℝ,
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) → Prescribed k p f s → Estimates s A := by
  let γ := min 1 ((p-1)/k)
  have hpk := div_pos (sub_pos.mpr hp) (Nat.cast_pos (α:=ℝ) |>.mpr hk0)
  have hγ : 0 < γ := lt_min one_pos hpk
  have hγk : γ < 2*(p-1)/k := by
    rw [mul_div_assoc]
    exact (min_le_right _ _).trans_lt (by linarith only [hpk])
  obtain ⟨u,hu,hmin⟩ := sphere_min (fun x hx => (hf2 x hx).continuousAt)
  obtain ⟨v,hv,hmax⟩ := sphere_max (fun x hx => (hf2 x hx).continuousAt)
  obtain ⟨C,hC,hb⟩ := exists_dataBound (rootDatum_positive hk hf)
    (fun x hx => datum_reg hk hf (hf2 _ hx) hx)
  let g (x : Ambient n) := ‖fderiv ℝ f x‖ / f x
  have hc (x : Ambient n) (hx : ‖x‖ = 1) : ContinuousAt g x :=
    ((hf2 x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.norm.div
      (hf2 x hx).continuousAt (hf x hx).ne'
  obtain ⟨y,hy,hy'⟩ := sphere_max hc
  obtain ⟨A,hA,hest⟩ := proposition_2_3_homogeneous hk0 hk hp hpp hγ (min_le_left _ _)
    hγk (hf _ hu) (hf _ hv) hC.le (g y)
  refine ⟨A,hA,fun s hs h => estimates_of_extend (fun _ hx => (hs _ hx).of_le (by norm_num)) ?_⟩
  exact hest f (extend s) (fun z hz => ⟨hmin _ hz,hmax _ hz⟩) hf2 hb
    (fun z hz => (sphericalGradient_le _ hz).trans ((div_le_iff₀ (hf _ hz)).mp (hy' _ hz)))
    (extend_homogeneous _) (fun z hz => extend_regular hz ((hs _ hz).of_le (by norm_num)))
    (extend_prescribed h) (trace_at_max_smooth hk0 hk hf (extend_homogeneous _)
      (fun z hz => extend_regular hz (hs _ hz)) (extend_prescribed h) hf2)

theorem root_derivatives (hk : k ≤ n) (hf : Positive f) (hf2 : ContDiffAt ℝ 2 f x)
    (hx : ‖x‖ = 1) {v : Ambient n} (hv : ‖v‖ = 1) (ht : ⟪x,v⟫ = 0) :
    let a := (k:ℝ)⁻¹
    first (rootDatum k f) x v / rootDatum k f x = a * (first f x v / f x) ∧
    second (rootDatum k f) x v / rootDatum k f x =
      a * (second f x v / f x) + a*(a-1)*(first f x v / f x)^2 := by
  let a := (k:ℝ)⁻¹
  let b := (n.choose k : ℝ) ^ a
  let u := f ∘ arc x v
  have hb : 0 < b := Real.rpow_pos_of_pos (choose_pos hk) _
  have hu : 0 < u 0 := by simpa [u] using hf _ hx
  have hc : ContDiffAt ℝ 2 u 0 := along_reg hf2 v
  have he : rootDatum k f ∘ arc x v = (fun t => u t ^ a * b) := by
    funext t
    rw [Function.comp_apply, rootDatum, Real.mul_rpow (choose_pos hk).le
      (hf _ (norm_arc hx hv ht t)).le, mul_comm]
    rfl
  have he' : rootDatum k f x = u 0 ^ a * b := by simpa using congrFun he 0
  have he'' : f x = u 0 := by simp [u]
  unfold first second
  rw [he, he', he'']
  constructor
  · have hd := (((hc.differentiableAt (by simp)).hasDerivAt.rpow_const (p := a)
      (.inl hu.ne')).mul_const b).deriv
    rw [hd, Real.rpow_sub_one hu.ne' a]
    change deriv u 0 * a * (u 0 ^ a / u 0) * b / (u 0 ^ a * b) = a * (deriv u 0 / u 0)
    have h := Real.rpow_pos_of_pos hu a
    field_simp
  · have h := second_product a hc (contDiffAt_const (c := b)) hu hb
    rw [h]
    simp [div_pow, u, a, mul_div_assoc]

/-- Bounds for the intrinsic derivatives of the normalized datum in terms
of the positive minimum and the C² norm of f. -/
theorem root_dataBound (hk : k ≤ n) (hm : 0 < m) (hM : 0 ≤ M)
    (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x)
    (hf : ∀ x, ‖x‖ = 1 → m ≤ f x ∧ ‖sphericalGradient f x‖ ≤ M ∧
      ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |second f x v| ≤ M) :
    let a := (k:ℝ)⁻¹
    DataBound (rootDatum k f) (a * (M/m) + |a * (a-1)| * (M/m)^2) := by
  intro a
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : Positive f := fun y hy => hm.trans_le (hf _ hy).1
  intro x hx v hv ht
  obtain ⟨hl, hg, hh⟩ := hf _ hx
  have h1 : |first f x v / f x| ≤ M/m := by
    rw [abs_div, abs_of_pos (hp _ hx), first, (along_arc
      ((hf2 x hx).differentiableAt (by simp)) v).deriv, ← sphericalGradient_pair f ht]
    exact div_le_div₀ hM ((abs_real_inner_le_norm (sphericalGradient f x) v).trans (by simpa [hv] using hg)) hm hl
  have h2 : |second f x v / f x| ≤ M/m := by
    rw [abs_div, abs_of_pos (hp _ hx)]
    exact div_le_div₀ hM (hh _ hv ht) hm hl
  obtain ⟨he,hd⟩ := root_derivatives hk hp (hf2 _ hx) hx hv ht
  rw [he,hd,abs_mul,abs_of_nonneg ha]
  constructor
  · exact (mul_le_mul_of_nonneg_left h1 ha).trans (le_add_of_nonneg_right (by positivity))
  · apply neg_le.mp
    refine (neg_le_abs _).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left h2 ha
    · rw [abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h1.trans (le_abs_self _))) (abs_nonneg _)

/-- Proposition 2.3. The same constant works for every positive datum with
lower bound m and spherical C² norm at most M, and for every solution. -/
theorem estimates_from_trace (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hm : 0 < m) (hM : 0 < M) :
    ∃ A, 0 < A ∧ ∀ f s : Ambient n → ℝ,
      (∀ x, ‖x‖ = 1 → m ≤ f x ∧ f x ≤ M ∧ ‖sphericalGradient f x‖ ≤ M ∧
        ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |second f x v| ≤ M) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) →
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y) → Prescribed k p f s →
      TraceAtMaximum k p (extend s) f → Estimates s A := by
  let γ := min 1 ((p-1)/k)
  have hpk := div_pos (sub_pos.mpr hp) (Nat.cast_pos (α:=ℝ) |>.mpr hk0)
  have hγ : 0 < γ := lt_min one_pos hpk
  have hγk : γ < 2*(p-1)/k := by
    rw [mul_div_assoc]
    exact (min_le_right _ _).trans_lt (by linarith only [hpk])
  let a := (k:ℝ)⁻¹
  let C := a * (M/m) + |a * (a-1)| * (M/m)^2
  have hC : 0 ≤ C := by unfold C a; positivity
  obtain ⟨A,hA,hest⟩ := proposition_2_3_homogeneous hk0 hk hp hpp hγ (min_le_left _ _)
    hγk hm hM hC (M/m)
  refine ⟨A,hA,fun f s hf hf2 hs h ht => estimates_of_extend hs ?_⟩
  have hb : DataBound (rootDatum k f) C := root_dataBound hk hm hM.le hf2
    (fun z hz => ⟨(hf _ hz).1,(hf _ hz).2.2⟩)
  have hL (z : Ambient n) (hz : ‖z‖ = 1) : ‖sphericalGradient f z‖ ≤ M/m * f z := by
    have hl := (hf _ hz).1
    rw [← div_le_iff₀ (hm.trans_le hl)]
    exact div_le_div₀ hM.le (hf _ hz).2.2.1 hm hl
  exact hest f (extend s) (fun z hz => ⟨(hf _ hz).1,(hf _ hz).2.1⟩) hf2 hb hL
    (extend_homogeneous _) (fun z hz => extend_regular hz (hs _ hz)) (extend_prescribed h) ht

theorem proposition_2_3_uniform (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hm : 0 < m) (hM : 0 < M) :
    ∃ A, 0 < A ∧ ∀ f s : Ambient n → ℝ,
      (∀ x, ‖x‖ = 1 → m ≤ f x ∧ f x ≤ M ∧ ‖sphericalGradient f x‖ ≤ M ∧
        ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |second f x v| ≤ M) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) →
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) → Prescribed k p f s → Estimates s A := by
  obtain ⟨A,hA,hest⟩ := estimates_from_trace hk0 hk hp hpp hm hM
  refine ⟨A,hA,fun f s hf hf2 hs h => hest _ _ hf hf2
    (fun _ hx => (hs _ hx).of_le (by norm_num)) h ?_⟩
  exact trace_at_max_smooth hk0 hk (fun _ hx => hm.trans_le (hf _ hx).1)
    (extend_homogeneous _) (fun _ hx => extend_regular hx (hs _ hx)) (extend_prescribed h) hf2

end PrescribedLp.Trace
