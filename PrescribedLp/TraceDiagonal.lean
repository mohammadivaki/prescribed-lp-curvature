import PrescribedLp.TraceMaximum
import PrescribedLp.Concavity
import PrescribedLp.Normalization

/-! # The trace and the supporting hyperplane in an arbitrary frame -/

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Trace

open ChouWang PrescribedLp.Gradient

variable {n k : ℕ} {p : ℝ} {x : Ambient n} {s f : Ambient n → ℝ}
variable {r : Fin n → ℝ} {e : Fin n → Ambient n}

theorem parseval {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis ι ℝ V) (v : V) :
    ∑ i, ⟪b i,v⟫ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) v, sq]

theorem parseval_tangent (b : OrthonormalBasis (Fin n) ℝ (tang x))
    {v : Ambient n} (hv : v ∈ tang x) :
    ∑ i, ⟪(b i : Ambient n),v⟫ ^ 2 = ‖v‖ ^ 2 := parseval b ⟨v,hv⟩

theorem parseval_frame (hx : ‖x‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0)
    {v : Ambient n} (hv : v ∈ tang x) :
    ∑ i, ⟪v,e i⟫ ^ 2 = ‖v‖ ^ 2 := by
  let d (i : Fin n) : tang x := ⟨e i,mem_tang.mpr (ht i)⟩
  have hd : Orthonormal ℝ d := orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp he i j)
  have hspan := hd.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin,tang_dim hx])
  have heq := parseval_tangent (OrthonormalBasis.mk hd hspan.ge) hv
  simpa only [OrthonormalBasis.coe_mk, d, real_inner_comm v] using heq

theorem diagonal (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) {b : OrthonormalBasis (Fin n) ℝ (tang x)}
    (hb : ∀ i, radii s x (b i) = r i • (b i : Ambient n)) (v : Ambient n) :
    radiiForm s s x v = ∑ i, ⟪(b i : Ambient n),v⟫ ^ 2 * r i := by
  let w : tang x := ⟨radii s x v, radii_on_tangent ho hs v⟩
  have hw := congrArg Subtype.val (b.sum_repr w)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
    OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] at hw
  rw [radiiForm_eq ho hs]
  change ⟪(w : Ambient n),v⟫ = _
  rw [← hw, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪(b i : Ambient n),(w : Ambient n)⟫ = r i * ⟪(b i : Ambient n),v⟫ := by
    rw [real_inner_comm]
    change ⟪radii s x v, (b i : Ambient n)⟫ = _
    rw [hessian_symm hs, hb, real_inner_smul_left]
  rw [real_inner_smul_left, h1]
  ring

theorem principal_diagonal (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) {b : OrthonormalBasis (Fin n) ℝ (tang x)}
    (hb : ∀ i, radii s x (b i) = r i • (b i : Ambient n)) (i : Fin n) :
    radiiForm s s x (b i) = r i := by
  rw [radiiForm_eq ho hs, hb, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Submodule.norm_coe, b.norm_eq_one, one_pow, mul_one]

/-- The trace in a fixed Euclidean frame. Homogeneity removes the radial entry. -/
def total (s : Ambient n → ℝ) (x : Ambient n) :=
  ∑ i, ⟪radii s x (EuclideanSpace.basisFun (Fin (n+1)) ℝ i),
    EuclideanSpace.basisFun (Fin (n+1)) ℝ i⟫

theorem sum_diagonal {ι : Type*} [Fintype ι]
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) {b : OrthonormalBasis (Fin n) ℝ (tang x)}
    (hb : ∀ i, radii s x (b i) = r i • (b i : Ambient n)) (d : ι → Ambient n)
    (hd : ∀ v ∈ tang x, ∑ i, ⟪v,d i⟫ ^ 2 = ‖v‖ ^ 2) :
    ∑ i, radiiForm s s x (d i) = ∑ i, r i := by
  simp_rw [diagonal ho hs hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, hd _ (b j).prop, Submodule.norm_coe, b.norm_eq_one, one_pow, one_mul]

theorem total_eq (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s s x) r) :
    total s x = ∑ i, r i := by
  obtain ⟨b,hb⟩ := principal_frame hx ho hs hr
  let d := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hd (v : Ambient n) (_ : v ∈ tang x) : ∑ i, ⟪v,d i⟫ ^ 2 = ‖v‖ ^ 2 := by
    simpa only [real_inner_comm v] using parseval d v
  simpa only [radiiForm_eq ho hs, total, d] using sum_diagonal ho hs hb d hd

theorem total_eq_frame (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s s x) r)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0) :
    ∑ i, radiiForm s s x (e i) = total s x := by
  obtain ⟨b,hb⟩ := principal_frame hx ho hs hr
  rw [total_eq hx ho hs hr]
  exact sum_diagonal ho hs hb e fun _ hv => parseval_frame hx he ht hv

theorem exists_max_total (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x) :
    ∃ x, ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → total s y ≤ total s x := by
  have hn : (Metric.sphere (0 : Ambient n) 1).Nonempty :=
    ⟨EuclideanSpace.basisFun (Fin (n+1)) ℝ 0, by
      rw [Metric.mem_sphere, dist_zero_right, OrthonormalBasis.norm_eq_one]⟩
  have hc : ContinuousOn (total s) (Metric.sphere 0 1) := by
    intro x hx
    rw [Metric.mem_sphere,dist_zero_right] at hx
    apply ContinuousAt.continuousWithinAt
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
    apply ContDiffAt.sum
    exact fun _ _ => (((grad_reg (hs _ hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).inner ℝ contDiffAt_const
  simpa only [Metric.mem_sphere, dist_zero_right, IsMaxOn, IsMaxFilter, Filter.eventually_principal]
    using (isCompact_sphere _ _).exists_isMaxOn hn hc

theorem majorant {a : Fin n → ℝ} (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s s x) r) (hrp : ∀ i, 0 < r i)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0) :
    speed k r ≤ ∑ i, speedWeight k a i * radiiForm s s x (e i) := by
  obtain ⟨b,hb⟩ := principal_frame hx ho hs hr
  refine speed_diagonal_majorant hk0 hk ha hrp (fun i j => ⟪(b j : Ambient n),e i⟫)
    (fun i => ?_) (fun j => ?_) _ (fun i => diagonal ho hs hb _)
  · rw [parseval_tangent b (mem_tang.mpr (ht i)), he.norm_eq_one, one_pow]
  · rw [parseval_frame hx he ht (b j).prop, Submodule.norm_coe, b.norm_eq_one, one_pow]

/-- The right hand side of the normalized speed equation. -/
def rhs (k : ℕ) (p : ℝ) (s f : Ambient n → ℝ) (x : Ambient n) :=
  s x ^ ((p - 1) / k) * rootDatum k f x

theorem rhs_eq (hk0 : 0 < k) (hk : k ≤ n) (hs : 0 < s x) (hf : 0 < f x)
    (hr : ∀ i, 0 < r i) (he : f x * s x ^ (p-1) * curvature k r = 1) :
    rhs k p s f x = speed k r := by
  rw [(fixed_iff hk0.ne' hk hs hf p hr).mpr he, exponent,
    Real.rpow_add_one hs.ne', mul_right_comm, mul_div_cancel_right₀ _ hs.ne', rhs]

/-- At a maximum of σ₁ the supporting plane yields
ΔF ≤ nF − σ₁ ∑ Fⁱⁱ. Since ∑ Fⁱⁱ ≥ 1 we have σ₁ ≤ nF − ΔF. -/
theorem speed_laplace {F : Ambient n → ℝ} (hk0 : 0 < k) (hk : k ≤ n)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y)
    (h : ∀ y, ‖y‖ = 1 → ∃ r : Fin n → ℝ,
      HasRadii y (radiiForm s s y) r ∧ (∀ i, 0 < r i) ∧ F y = speed k r)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → total s y ≤ total s x)
    (hF : ContDiffAt ℝ 2 F x) :
    0 ≤ total s x ∧ ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      ∑ i, deriv (deriv (F ∘ arc x (b i))) 0 ≤ n * F x - total s x := by
  have h3 (y : Ambient n) (hy : ‖y‖ = 1) := (hs y hy).of_le (m:=3) (by norm_num)
  obtain ⟨r, hr, hp, he⟩ := h _ hx
  obtain ⟨b,hb⟩ := principal_frame hx ho (h3 _ hx) hr
  let d (i : Fin n) : Ambient n := b i
  have hd : Orthonormal ℝ d := b.orthonormal.comp_linearIsometry (tang x).subtypeₗᵢ
  have ht (i : Fin n) : ⟪x,d i⟫ = 0 := mem_tang.mp (b i).prop
  have hn (j : Fin n) (t : ℝ) := norm_arc hx (hd.norm_eq_one j) (ht j) t
  have hdx (i : Fin n) : radiiForm s s x (d i) = r i := principal_diagonal ho (h3 _ hx) hb i
  have het := total_eq_frame hx ho (h3 _ hx) hr hd ht
  have hT : 0 ≤ total s x := by
    rw [← het]
    simp_rw [hdx]
    exact Finset.sum_nonneg fun i _ => (hp i).le
  refine ⟨hT,b,le_trans (laplace_bound_with_trace (e:=d) ho (hs _ hx) hF ?_
    (fun i => (speedWeight_pos hk0 hk hp i).le) ?_ ?_) ?_⟩
  · intro j t
    obtain ⟨r',hr',_⟩ := h _ (hn j t)
    unfold component
    rw [total_eq_frame (hn j t) ho (h3 _ (hn j t)) hr' (frame_orthonormal hx hd ht j t)
      (frame_tang hx hd ht j t), total_eq_frame hx ho (h3 _ hx) hr hd ht]
    exact hmax _ (hn j t)
  · simp_rw [hdx, he]
    exact speed_euler hk0 hk hp
  · intro j t
    obtain ⟨r',hr',hp',he'⟩ := h _ (hn j t)
    rw [he']
    exact majorant hk0 hk hp (hn j t) ho (h3 _ (hn j t)) hr' hp'
      (frame_orthonormal hx hd ht j t) (frame_tang hx hd ht j t)
  · rw [het]
    exact sub_le_sub_left (le_mul_of_one_le_left hT (sum_speedWeight_ge_one hk0 hk hp)) _

/-- At a maximum of the trace, ΔF ≤ nF in a principal frame. -/
theorem prescribed_laplace (hk0 : 0 < k) (hk : k ≤ n) (hf : Positive f)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) (h : Prescribed k p f s)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → total s y ≤ total s x)
    (hF : ContDiffAt ℝ 2 (rhs k p s f) x) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      ∑ i, deriv (deriv (rhs k p s f ∘ arc x (b i))) 0 ≤ n * rhs k p s f x := by
  have he (y) (hy : ‖y‖ = 1) : ∃ r : Fin n → ℝ, HasRadii y (radiiForm s s y) r ∧
      (∀ i, 0 < r i) ∧ rhs k p s f y = speed k r := by
    obtain ⟨r,hr,hp,he⟩ := h.2.2.2 _ hy
    exact ⟨r,hr,hp,rhs_eq hk0 hk (h.2.1 _ hy) (hf _ hy) hp he⟩
  obtain ⟨hT,b,hb⟩ := speed_laplace hk0 hk ho hs he hx hmax hF
  exact ⟨b,hb.trans (sub_le_self _ hT)⟩

end PrescribedLp.Trace
