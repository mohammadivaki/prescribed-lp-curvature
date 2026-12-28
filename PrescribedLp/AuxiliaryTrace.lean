import PrescribedLp.TraceProduct
import PrescribedLp.Height

/-! # The maximum of the Laplacian in Proposition 3.1 -/

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace PrescribedLp

open ChouWang PrescribedLp.Gradient

variable {n k : ℕ} {x : Ambient n} {s v f : Ambient n → ℝ} {e : Fin n → Ambient n}
  {r : Fin n → ℝ} {q : ℝ}

/-- Adding a multiple of the metric translates each principal radius by that multiple. -/
theorem HasRadii.translate (hr : HasRadii x (radiiForm s v x) r) (u : Ambient n → ℝ) :
    HasRadii x (radiiForm s u x) (fun i => r i + (u x - v x)) := by
  intro i
  constructor
  · obtain ⟨L,hL,hD,h⟩ := (hr i).1
    refine ⟨L,hL,hD,fun z hz h₁ => ?_⟩
    specialize h z hz h₁
    unfold radiiForm at *
    linarith
  · rintro a ⟨L,hL,hD,h⟩
    apply sub_le_iff_le_add.mp
    apply (hr i).2
    refine ⟨L,hL,hD,fun z hz h₁ => ?_⟩
    specialize h z hz h₁
    unfold radiiForm at *
    linarith

namespace Trace

def lap (s : Ambient n → ℝ) (x : Ambient n) := total s x - n * s x

theorem lap_eq (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s v x) r)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0) :
    ∑ i, second s x (e i) = lap s x := by
  have heq := total_eq_frame hx ho hs (hr.translate s) he ht
  simp only [radiiForm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at heq
  exact eq_sub_iff_add_eq.mpr heq

theorem lap_eq_sum (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s v x) r) :
    lap s x + n * v x = ∑ i, r i := by
  rw [lap, total_eq hx ho hs (hr.translate s), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem exists_max_lap (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x) :
    ∃ x, ‖x‖ = 1 ∧ ∀ y, ‖y‖ = 1 → lap s y ≤ lap s x := by
  apply sphere_max
  intro x hx
  apply ContinuousAt.sub _ (continuousAt_const.mul (hs _ hx).continuousAt)
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  apply ContDiffAt.sum
  exact fun _ _ => (((grad_reg (hs _ hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).inner ℝ contDiffAt_const

def hess (s : Ambient n → ℝ) (x : Ambient n) (e : Fin n → Ambient n) (j i : Fin n) (t : ℝ) :=
  component s x e j i t - (s ∘ arc x (e j)) t

@[simp] theorem hess_value (s : Ambient n → ℝ) (x : Ambient n) (e : Fin n → Ambient n)
    (j i : Fin n) (t : ℝ) :
    hess s x e j i t = second s (arc x (e j) t) (frame x e j t i) := by
  simp [hess, component, radiiForm, second]

theorem hess_reg (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (e : Fin n → Ambient n) (j i : Fin n) :
    ContDiffAt ℝ 2 (hess s x e j i) 0 :=
  (component_reg ho hs e j i).sub (along_reg (hs.of_le (by norm_num)) (e j))

theorem hess_commute (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (e : Fin n → Ambient n) (j i : Fin n) :
    deriv (deriv (hess s x e j i)) 0 - deriv (deriv (hess s x e i j)) 0 =
      2 * second s x (e i) - 2 * second s x (e j) := by
  have h2 := hs.of_le (m := 2) (by norm_num)
  have hc := component_commute ho hs e j i
  unfold radiiForm at hc
  unfold hess second
  rw [second_sub (component_reg ho hs e j i) (along_reg h2 _),
    second_sub (component_reg ho hs e i j) (along_reg h2 _)]
  linarith only [hc]

theorem hess_bound (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x)
    (hmax : ∀ j t, ∑ i, hess s x e j i t ≤ ∑ i, second s x (e i))
    (i : Fin n) :
    ∑ j, deriv (deriv (hess s x e j i)) 0 ≤
      2 * n * second s x (e i) - 2 * ∑ j, second s x (e j) := by
  have hmax' : IsLocalMax (fun t => ∑ j, hess s x e i j t) 0 :=
    Eventually.of_forall fun t => by simpa using hmax i t
  have hc : ContDiffAt ℝ 2 (fun t => ∑ j, hess s x e i j t) 0 :=
    ContDiffAt.sum fun j _ => hess_reg ho hs e i j
  have hdd := second_deriv_nonpos hmax' hc.continuousAt
  rw [second_sum (hess_reg ho hs e i)] at hdd
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => hess_commute ho hs e j i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  linarith only [hsum,hdd]

theorem auxiliary_majorant {a : Fin n → ℝ} (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hx : ‖x‖ = 1) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s v x) r) (hrp : ∀ i, 0 < r i)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0) :
    speed k r ≤ ∑ i, speedWeight k a i * (second s x (e i) + v x) := by
  obtain ⟨b,hb⟩ := principal_frame hx ho hs (hr.translate s)
  have heq (i : Fin n) : ∑ j, ⟪(b j : Ambient n),e i⟫ ^ 2 = 1 := by
    rw [parseval_tangent b (mem_tang.mpr (ht i)), he.norm_eq_one, one_pow]
  refine speed_diagonal_majorant hk0 hk ha hrp (fun i j => ⟪(b j : Ambient n),e i⟫)
    heq (fun j => ?_) _ (fun i => ?_)
  · rw [parseval_frame hx he ht (b j).prop, Submodule.norm_coe, b.norm_eq_one, one_pow]
  · have h := diagonal ho hs hb (e i)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, heq, one_mul] at h
    change second s x (e i) + s x = _ at h
    linarith only [h]

theorem second_add {g h : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0) :
    deriv (deriv (fun t => g t + h t)) 0 = deriv (deriv g) 0 + deriv (deriv h) 0 := by
  have H := second_sub hg (hh.neg)
  have he : deriv (fun t => -h t) = -deriv h := funext fun _ => deriv.neg
  have he' : deriv (-deriv h) = -deriv (deriv h) := funext fun _ => deriv.neg
  rw [he, he'] at H
  simpa only [Pi.neg_apply, sub_neg_eq_add] using H

theorem auxiliary_laplace_frame {d : ℝ}
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y) (hs : ContDiffAt ℝ 4 s x)
    (hv : ContDiffAt ℝ 2 v x) (hF : ContDiffAt ℝ 2 f x)
    (hmax : ∀ i, ∑ j, deriv (deriv (hess s x e j i)) 0 ≤
      d * second s x (e i) - 2 * ∑ j, second s x (e j))
    (hT : ∑ i, second v x (e i) ≤ 2 * ∑ i, second s x (e i) + d * v x)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i * (second s x (e i) + v x) = f x)
    (hplane : ∀ j t, f (arc x (e j) t) ≤
      ∑ i, w i * (hess s x e j i t + v (arc x (e j) t))) :
    ∑ j, second f x (e j) ≤ d * f x := by
  have h1 (j : Fin n) : second f x (e j) ≤
      ∑ i, w i * (deriv (deriv (hess s x e j i)) 0 + second v x (e j)) := by
    let A (i : Fin n) (t : ℝ) := w i * (hess s x e j i t + (v ∘ arc x (e j)) t)
    have hc (i : Fin n) : ContDiffAt ℝ 2 (A i) 0 :=
      contDiffAt_const.mul ((hess_reg ho hs e j i).add (along_reg hv _))
    have hsum : ContDiffAt ℝ 2 (fun t => ∑ i, A i t) 0 :=
      ContDiffAt.sum fun i _ => hc i
    have hh := second_le_of_touch (along_reg hF (e j)) hsum
      (Eventually.of_forall (hplane j)) (by simp [A,he])
    rw [second_sum hc] at hh
    apply hh.trans_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold A
    rw [second_const_mul, second_add (hess_reg ho hs e j i) (along_reg hv (e j))]
    rfl
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j).trans ?_
  rw [Finset.sum_comm, ← he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum, mul_left_comm d, Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  linarith only [hmax i, hT]

/-- The factor d is 2n at a maximum of Δs and n at a maximum of Δs + ns. -/
theorem auxiliary_laplace_from {d : ℝ} (hk0 : 0 < k) (hk : k ≤ n)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) (h : Auxiliary k q v f s)
    (hx : ‖x‖ = 1) (hmax : ∀ e : Fin n → Ambient n, Orthonormal ℝ e → (∀ i, ⟪x,e i⟫ = 0) →
      ∀ i, ∑ j, deriv (deriv (hess s x e j i)) 0 ≤
        d * second s x (e i) - 2 * ∑ j, second s x (e j))
    (hv : ContDiffAt ℝ 2 v x) (hF : ContDiffAt ℝ 2 (fun y => s y ^ q * (f y / v y)) x) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      2 * lap s x + d * v x < ∑ i, second v x (b i) ∨
      ∑ i, second (fun y => s y ^ q * (f y / v y)) x (b i) ≤ d * (s x ^ q * (f x / v x)) := by
  have h3 (y : Ambient n) (hy : ‖y‖ = 1) := (hs y hy).of_le (m:=3) (by norm_num)
  obtain ⟨r, hr, hp, he⟩ := h.2.2 _ hx
  obtain ⟨b,hb⟩ := principal_frame hx ho (h3 _ hx) (hr.translate s)
  let d (i : Fin n) : Ambient n := b i
  have hd : Orthonormal ℝ d := b.orthonormal.comp_linearIsometry (tang x).subtypeₗᵢ
  have ht (i : Fin n) : ⟪x,d i⟫ = 0 := mem_tang.mp (b i).prop
  have hn (j : Fin n) (t : ℝ) := norm_arc hx (hd.norm_eq_one j) (ht j) t
  have hdx (i : Fin n) : second s x (d i) + v x = r i := by
    have H := principal_diagonal ho (h3 _ hx) hb i
    change second s x (d i) + s x = r i + (s x - v x) at H
    linarith only [H]
  refine ⟨b, or_iff_not_imp_left.mpr fun hT => ?_⟩
  apply auxiliary_laplace_frame (e := d) ho (hs _ hx) hv hF (hmax d hd ht) _
    (fun i => (speedWeight_pos hk0 hk hp i).le)
  · simp_rw [hdx]
    rw [speed_euler hk0 hk hp,he,mul_div_assoc]
  · intro j t
    obtain ⟨r',hr',hp',he'⟩ := h.2.2 _ (hn j t)
    simp only [hess_value, ← mul_div_assoc, ← he']
    exact auxiliary_majorant hk0 hk hp (hn j t) ho (h3 _ (hn j t)) hr' hp'
      (frame_orthonormal hx hd ht j t) (frame_tang hx hd ht j t)
  · rw [lap_eq hx ho (h3 _ hx) hr hd ht]
    exact le_of_not_gt hT

/-- The two alternatives at a maximum of Δs on p. 9. -/
theorem auxiliary_laplace (hk0 : 0 < k) (hk : k ≤ n)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) (h : Auxiliary k q v f s)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → lap s y ≤ lap s x)
    (hv : ContDiffAt ℝ 2 v x) (hF : ContDiffAt ℝ 2 (fun y => s y ^ q * (f y / v y)) x) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      2 * lap s x + 2 * n * v x < ∑ i, second v x (b i) ∨
      ∑ i, second (fun y => s y ^ q * (f y / v y)) x (b i) ≤ 2 * n * (s x ^ q * (f x / v x)) := by
  refine auxiliary_laplace_from (d:=2*n) hk0 hk ho hs h hx ?_ hv hF
  intro e he ht
  apply hess_bound ho (hs _ hx)
  intro j t
  have hn := norm_arc hx (he.norm_eq_one j) (ht j) t
  have h3 (y : Ambient n) (hy : ‖y‖ = 1) := (hs y hy).of_le (m:=3) (by norm_num)
  obtain ⟨r,hr,_⟩ := h.2.2 _ hx
  obtain ⟨r',hr',_⟩ := h.2.2 _ hn
  simp only [hess_value]
  rw [lap_eq hn ho (h3 _ hn) hr' (frame_orthonormal hx he ht j t)
    (frame_tang hx he ht j t), lap_eq hx ho (h3 _ hx) hr he ht]
  exact hmax _ hn

theorem hess_bound_total (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x)
    (hmax : ∀ j t, ∑ i, component s x e j i t ≤ ∑ i, radiiForm s s x (e i))
    (i : Fin n) :
    ∑ j, deriv (deriv (hess s x e j i)) 0 ≤
      n * second s x (e i) - 2 * ∑ j, second s x (e j) := by
  have hc := component_bound ho hs hmax i
  simp only [radiiForm,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hc
  have he (j : Fin n) : deriv (deriv (hess s x e j i)) 0 =
      deriv (deriv (component s x e j i)) 0 - second s x (e j) :=
    second_sub (component_reg ho hs e j i) (along_reg (hs.of_le (by norm_num)) (e j))
  simp only [he,Finset.sum_sub_distrib,second]
  linarith only [hc]

/-- At a maximum of Δs + ns the shift v need not coincide with s. -/
theorem auxiliary_total (hk0 : 0 < k) (hk : k ≤ n)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) (h : Auxiliary k q v f s)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → total s y ≤ total s x)
    (hv : ContDiffAt ℝ 2 v x) (hF : ContDiffAt ℝ 2 (fun y => s y ^ q * (f y / v y)) x) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (tang x),
      2 * lap s x + n * v x < ∑ i, second v x (b i) ∨
      ∑ i, second (fun y => s y ^ q * (f y / v y)) x (b i) ≤ n * (s x ^ q * (f x / v x)) := by
  refine auxiliary_laplace_from (d:=n) hk0 hk ho hs h hx ?_ hv hF
  intro e he ht
  apply hess_bound_total ho (hs _ hx)
  intro j t
  have hn := norm_arc hx (he.norm_eq_one j) (ht j) t
  have h3 (y : Ambient n) (hy : ‖y‖ = 1) := (hs y hy).of_le (m:=3) (by norm_num)
  obtain ⟨r,hr,_⟩ := h.2.2 _ hx
  obtain ⟨r',hr',_⟩ := h.2.2 _ hn
  unfold component
  rw [total_eq_frame hn ho (h3 _ hn) (hr'.translate s) (frame_orthonormal hx he ht j t)
    (frame_tang hx he ht j t), total_eq_frame hx ho (h3 _ hx) (hr.translate s) he ht]
  exact hmax _ hn

end Trace
end PrescribedLp
