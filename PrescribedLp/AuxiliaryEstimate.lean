import PrescribedLp.AuxiliaryInterpolation
import PrescribedLp.Maclaurin
import PrescribedLp.GradientEstimate

/-! # The uniform estimates of Proposition 3.1 and Corollary 3.2 -/

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace PrescribedLp

open ChouWang PrescribedLp.Gradient Trace

variable {n k : ℕ} {x u : Ambient n} {s v f : Ambient n → ℝ}
  {q a b d D S C V : ℝ}

namespace Trace

/-- After division by the right hand side of (3.2), the term containing
q(q−1) is nonnegative. -/
theorem auxiliary_product_bound {G : ℝ} (hq : 1 < q) (hs : ContDiffAt ℝ 2 s x)
    (hf : ContDiffAt ℝ 2 f x) (hsp : 0 < s x) (hfp : 0 < f x)
    (h₁ : |first s x u| ≤ G)
    (h₂ : |first f x u / f x| ≤ C) (h₃ : -C ≤ second f x u / f x) :
    q * second s x u / s x - 2*q*(G*C)/s x - C ≤
      second (fun y => s y ^ q * f y) x u / (s x ^ q * f x) := by
  rw [second_direction q hs hf hsp hfp]
  have hq' : 0 < q := by linarith
  have hn : 0 ≤ q * (q-1) * first s x u ^ 2 / s x ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hq'.le (sub_nonneg.mpr hq.le)) (sq_nonneg _))
      (sq_nonneg _)
  have he : |first s x u * (first f x u / f x)| ≤ G*C := by
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_le.mp he).1 (show 0 ≤ 2*q by positivity)) hsp.le
  rw [mul_neg,neg_div] at hm
  linarith only [hn,hm,h₃]

def lapBound (n : ℕ) (S b C V : ℝ) :=
  max ((n:ℝ)*V/2) (2*((2*n + n*C)*S) + (n+1)*b + 16*(n*C)^2*S)

theorem lapBound_mono {U : ℝ} (hC : 0 ≤ C) (h : S ≤ U) :
    lapBound n S b C V ≤ lapBound n U b C V := by
  unfold lapBound
  gcongr

theorem auxiliary_estimate (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) (h : Auxiliary k q v f s)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → lap s y ≤ lap s x)
    (hb : 0 ≤ b) (hv : ∀ y, ‖y‖ = 1 → v y ≤ b) (hS : ∀ y, ‖y‖ = 1 → s y ≤ S)
    (hvp : 0 < v x) (hfp : 0 < f x)
    (hv2 : ContDiffAt ℝ 2 v x) (hf2 : ContDiffAt ℝ 2 f x)
    (hC : 0 ≤ C) (hd : DataBound (fun y => f y / v y) C)
    (hV : ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 → second v x u ≤ V) :
    lap s x ≤ lapBound n S b C V := by
  have hsp := h.2.1 _ hx
  have hs2 (y : Ambient n) (hy : ‖y‖ = 1) := (hs y hy).of_le (m := 2) (by norm_num)
  let g := fun y => f y / v y
  have hg : ContDiffAt ℝ 2 g x := hf2.div hv2 hvp.ne'
  have hgp : 0 < g x := div_pos hfp hvp
  obtain ⟨e,he⟩ := auxiliary_laplace hk0 hk ho hs h hx hmax hv2
    (((hs2 x hx).rpow contDiffAt_const hsp.ne').mul hg)
  have ht (i : Fin n) : ⟪x,(e i : Ambient n)⟫ = 0 := mem_tang.mp (e i).prop
  rcases he with he | he
  · apply le_max_of_le_left
    have hu := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hV (e i) (e.norm_eq_one i) (ht i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    linarith only [he,hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hvp.le]
  apply le_max_of_le_right
  obtain ⟨r, hr, _⟩ := h.2.2 _ hx
  have hD (i : Fin n) := hd x hx _ (e.norm_eq_one i) (ht i)
  obtain ⟨G,hG,hg'⟩ := h.gradient_interpolation (hk0.trans_le hk) ho
    (fun z hz => (hs _ hz).of_le (by norm_num)) hx hmax hb hv hS
  have hL := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    auxiliary_product_bound (u := (e i : Ambient n)) hq (hs2 _ hx) hg hsp hgp
      (hg' _ hx (e i) (e.norm_eq_one i) (ht i))
      (hD i).1 (hD i).2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul, ← Finset.sum_div, lap_eq (e := fun i => (e i : Ambient n)) hx ho
    ((hs _ hx).of_le (by norm_num)) hr
      (e.orthonormal.comp_linearIsometry (tang x).subtypeₗᵢ) ht] at hL
  have hR := hL.trans ((div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hsp q) hgp)).mpr he)
  field_simp at hR
  have h₀ : 0 < q := by linarith
  apply absorb_gradient (hsp.trans_le (hS _ hx)) hG
  apply le_of_mul_le_mul_left _ h₀
  have h₁ : s x ≤ q * S := (hS _ hx).trans (le_mul_of_one_le_left
    (hsp.le.trans (hS _ hx)) hq.le)
  linarith only [hR, mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 2*(n:ℝ)+n*C by positivity)]

end Trace

theorem Auxiliary.extend_solution (h : Auxiliary k q v f s)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) :
    Auxiliary k q v f (extend s) := by
  refine ⟨⟨fun y hy => (extend_regular hy (hs _ hy)).continuousAt, ?_⟩, ?_, ?_⟩
  · intro y u hy hu htu
    rw [extend_arc _ hy hu htu]
    exact h.1.2 y u hy hu htu
  · intro y hy
    rw [extend_eq _ hy]
    exact h.2.1 _ hy
  intro y hy
  obtain ⟨r, hr, hp, he⟩ := h.2.2 _ hy
  refine ⟨r,hr.congr ?_,hp,?_⟩
  · intro u hu htu
    rw [radiiForm,radiiForm,extend_arc _ hy hu htu]
  · rwa [extend_eq _ hy]

/-- Proposition 3.1. The constant only uses bounds for the data, the first
two derivatives of f/v and the second derivatives of v. -/
theorem Auxiliary.proposition_3_1 (h : Auxiliary k q v f s)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (ha : 0 < a) (hd : 0 < d) (hC : 0 ≤ C)
    (hv : ∀ x, ‖x‖ = 1 → v x ∈ Set.Icc a b)
    (hf : ∀ x, ‖x‖ = 1 → f x ∈ Set.Icc d D)
    (hv2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 v x)
    (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x)
    (hdata : DataBound (fun y => f y / v y) C)
    (hV : ∀ x, ‖x‖ = 1 → ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 → second v x u ≤ V)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y)
    (hx : ‖x‖ = 1) :
    (a^2 / D) ^ q⁻¹ ≤ s x ∧ s x ≤ (b^2 / d) ^ q⁻¹ ∧
    ∀ r, HasRadii x (radiiForm s v x) r →
      ∑ i, r i ≤ lapBound n ((b^2/d) ^ q⁻¹) b C V + n*b := by
  have he := h.extend_solution hs
  have hs4 (y : Ambient n) (hy : ‖y‖ = 1) := extend_regular hy (hs y hy)
  have hs3 (y : Ambient n) (hy : ‖y‖ = 1) := (hs4 y hy).of_le (m := 3) (by norm_num)
  have hb := (ha.trans_le (hv x hx).1).trans_le (hv x hx).2
  have hq' := zero_lt_one.trans hq
  have hheight := h.height hk0.ne' hk hq' ha hd hv hf hx
  refine ⟨hheight.1,hheight.2,fun r hr => ?_⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_lap hs3
  have hL := auxiliary_estimate hk0 hk hq (extend_homogeneous _) hs4 he hz hmax
    hb.le (fun y hy => (hv y hy).2)
    (fun y hy => (he.height hk0.ne' hk hq' ha hd hv hf hy).2)
    (ha.trans_le (hv _ hz).1) (hd.trans_le (hf _ hz).1) (hv2 _ hz) (hf2 _ hz)
    hC hdata (hV _ hz)
  have hr' : HasRadii x (radiiForm (extend s) v x) r := by
    apply hr.congr
    intro u hu hxu
    rw [radiiForm,radiiForm,extend_arc _ hx hu hxu]
  rw [← lap_eq_sum hx (extend_homogeneous _) (hs3 _ hx) hr']
  exact add_le_add ((hmax _ hx).trans hL)
    (mul_le_mul_of_nonneg_left (hv _ hx).2 (Nat.cast_nonneg _))

/-- The uniform estimates for the method of continuity, including the
lower bound in Corollary 3.2. -/
def AuxiliaryEstimates (v s : Ambient n → ℝ) (A : ℝ) :=
  ∀ x, ‖x‖ = 1 → 1/A ≤ s x ∧ s x ≤ A ∧ ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 →
    |first s x u| ≤ A ∧ |second s x u| ≤ A ∧
    1/A ≤ radiiForm s v x u ∧ radiiForm s v x u ≤ A

theorem root_range {z : ℝ} (hz : 0 < z) (hq : 1 < q) :
    min 1 z ≤ z ^ q⁻¹ ∧ z ^ q⁻¹ ≤ max 1 z := by
  have hi := inv_nonneg.mpr (zero_lt_one.trans hq).le
  have hi' : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  rcases le_total z 1 with h|h
  · exact ⟨(min_le_right _ _).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz h hi'),
      (Real.rpow_le_one hz.le h hi).trans (le_max_left _ _)⟩
  exact ⟨(min_le_left _ _).trans (Real.one_le_rpow h hi),
    le_trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h hi')
      (le_max_right _ _)⟩

/-- A common bound for all eligible k and all q > 1 in (3.2). -/
theorem auxiliary_uniform (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hD : 0 < D) (hC : 0 ≤ C) (V : ℝ) :
    ∃ A, 0 < A ∧ ∀ k, 0 < k → k ≤ n → ∀ q : ℝ, 1 < q → ∀ v f s : Ambient n → ℝ,
      (∀ x, ‖x‖ = 1 → v x ∈ Set.Icc a b) →
      (∀ x, ‖x‖ = 1 → f x ∈ Set.Icc d D) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 v x) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) →
      DataBound (fun y => f y / v y) C →
      (∀ x, ‖x‖ = 1 → ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 → second v x u ≤ V) →
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) →
      Auxiliary k q v f s → AuxiliaryEstimates v s A := by
  let m := min 1 (a^2 / D)
  let U := max 1 (b^2 / d)
  let T := max 1 (lapBound n U b C V + n*b)
  let L := ((a^2 / D) * d / b) ^ n / T ^ (n-1)
  have hm : 0 < m := by unfold m; positivity
  have hU : 0 < U := by unfold U; positivity
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : 0 < L := by unfold L; positivity
  let A := 1/m + 1/L + U + b + T
  have hA : 0 < A := by unfold A; positivity
  have hbound {z : ℝ} (hz : 0 < z) (hzA : 1/z ≤ A) : 1/A ≤ z := by
    exact (div_le_iff₀ hA).mpr (((div_le_iff₀ hz).mp hzA).trans_eq (mul_comm _ _))
  have hm' := hbound hm (by unfold A; linarith [one_div_pos.mpr hL])
  have hL' := hbound hL (by unfold A; linarith [one_div_pos.mpr hm])
  have hU' : U + b + T ≤ A := by unfold A; linarith [one_div_pos.mpr hL,one_div_pos.mpr hm]
  have hT' : T ≤ A := by unfold A; linarith [one_div_pos.mpr hL,one_div_pos.mpr hm]
  refine ⟨A,hA,fun k hk0 hk q hq v f s hv hf hv2 hf2 hdata hV hs h x hx => ?_⟩
  have hq' := zero_lt_one.trans hq
  have hn := hk0.trans_le hk
  have hl : m ≤ (a^2/D)^q⁻¹ := (root_range (by positivity) hq).1
  have hu : (b^2/d)^q⁻¹ ≤ U := (root_range (by positivity) hq).2
  have ht (z) (hz : ‖z‖ = 1) (r) (hr : HasRadii z (radiiForm s v z) r) :
      ∑ i, r i ≤ T := by
    have hh := (h.proposition_3_1 hk0 hk hq ha hd hC hv hf hv2 hf2 hdata hV hs hz).2.2 r hr
    exact hh.trans (le_max_of_le_right (add_le_add_left (lapBound_mono hC hu) _))
  obtain ⟨r, hr, hp, _⟩ := h.2.2 _ hx
  have htr : ∑ i, r i ≤ T := ht x hx r hr
  have hrup (i : Fin n) : r i ≤ T :=
    (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)).trans htr
  have hrl := h.corollary_3_2 hk0.ne' hk hq' ha hd hv hf hx hr hrup
  have hF (y : Ambient n) (hy : ‖y‖ = 1) : s y ≤ U :=
    (h.height hk0.ne' hk hq' ha hd hv hf hy).2.trans hu
  have hmx := hl.trans (h.height hk0.ne' hk hq' ha hd hv hf hx).1
  refine ⟨hm'.trans hmx,(hF _ hx).trans (by linarith only [hU',hb,hT]),
    fun u hu hxu => ?_⟩
  have hg := h.first_from_trace hn (fun z hz => (hs _ hz).of_le (by norm_num))
    hb.le hv ha hF hT ht hx hu hxu
  have hl' := hL'.trans ((hrl _).trans (hr.first_le hn hx hu hxu))
  have hu' := (hr.le_trace hn (fun i => (hp i).le) hu hxu).trans (htr.trans hT')
  refine ⟨hg.trans hU', ?_, hl', hu'⟩
  change 1/A ≤ second s x u + v x at hl'
  change second s x u + v x ≤ A at hu'
  exact abs_le.mpr ⟨by linarith only [hl', (hv _ hx).2, hU', hU, hT, one_div_pos.mpr hA],
    by linarith only [hu', ha, (hv _ hx).1]⟩

end PrescribedLp
