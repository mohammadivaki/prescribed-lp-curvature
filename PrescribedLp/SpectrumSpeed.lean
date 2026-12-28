import PrescribedLp.Weights
import PrescribedLp.Sphere

/-!
# Linearization at the unit sphere

With the normalization of §3, we have $F^{ij} = \delta^{ij}/n$ at the identity.
-/

noncomputable section

open Finset Filter Set Topology
open scoped InnerProductSpace

namespace PrescribedLp

variable {n k : ℕ}

theorem logWeight_one (hk : k ≤ n) (i : Fin n) :
    logWeight k (fun _ : Fin n ↦ 1) i = (k:ℝ)/n := by
  have he (j : Fin n) :
      logWeight k (fun _ : Fin n ↦ 1) j = logWeight k (fun _ : Fin n ↦ 1) i := by
    let e := Equiv.swap i j
    have hei : e.symm i = j := by simp [e]
    unfold logWeight
    congr 1
    refine sum_nbij' (fun I ↦ I.map e.toEmbedding) (fun I ↦ I.map e.symm.toEmbedding)
      ?_ ?_ ?_ ?_ ?_
    · intro I hI
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hI).2]⟩
    · intro I hI
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hI).2]⟩
    · intro I _
      ext x
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
    · intro I _
      ext x
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    · intro I _
      simp [mem_map_equiv,hei]
  have h := logWeight_euler (r := fun _ : Fin n ↦ 1) hk (fun _ ↦ one_pos)
  simp only [mul_one, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  rw [eq_div_iff hn, mul_comm, h]

/-- At the unit sphere the derivative of the speed is the mean of the
variations of the principal radii. -/
theorem speed_deriv_one (hk0 : k ≠ 0) (hk : k ≤ n)
    {r : ℝ → Fin n → ℝ} (h0 : r 0 = fun _ ↦ 1) {w : Fin n → ℝ}
    (hd : ∀ i, HasDerivAt (fun t ↦ r t i) (w i) 0) :
    HasDerivAt (fun t ↦ speed k (r t)) ((∑ i, w i) / n) 0 := by
  have hr : ∀ i, 0 < r 0 i := by simp [h0]
  have h := curvature_deriv k hk hr hd
  have hc : curvature k (r 0) = (n.choose k:ℝ) := by simp [h0, curvature_const]
  have hp := (choose_pos hk).ne'
  have hdiv := (hasDerivAt_const (0:ℝ) (n.choose k:ℝ)).div h (hc.trans_ne hp)
  have he := hdiv.rpow_const (p := (k:ℝ)⁻¹) (Or.inl (by simp [hc,hp]))
  convert he using 1
  · rfl
  simp only [Pi.div_apply,hc,div_self hp,Real.one_rpow]
  simp only [h0,logWeight_one hk, ← mul_sum]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk0
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
  field_simp
  ring

/-- The order of the radii is preserved along an affine variation with
positive parameter. -/
theorem HasRadii.affine {x : Ambient n} {Q : Ambient n → ℝ} {r : Fin n → ℝ}
    (hr : HasRadii x Q r) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    HasRadii x (fun u ↦ b + t * Q u) (fun i ↦ b + t * r i) := by
  intro i
  constructor
  · obtain ⟨L,hL,hD,h⟩ := (hr i).1
    exact ⟨L,hL,hD,fun u hu hu' ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left (h u hu hu') ht.le) _⟩
  · rintro a ⟨L,hL,hD,h⟩
    have hh : (a-b)/t ≤ r i := by
      apply (hr i).2
      refine ⟨L,hL,hD,fun u hu hu' ↦ ?_⟩
      rw [div_le_iff₀ ht, mul_comm]
      linarith [h u hu hu']
    rw [div_le_iff₀ ht] at hh
    linarith

/-- Addition of the identity to the variation of the Hessian. -/
theorem HasRadii.at_one {x : Ambient n} {u : Ambient n → ℝ} {r : Fin n → ℝ}
    (hr : HasRadii x (radiiForm u 0 x) r) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    HasRadii x (radiiForm (fun y ↦ 1 + t * u y) (fun _ ↦ 1 + t * v) x)
      (fun i ↦ 1 + t * (r i + v)) := by
  convert hr.affine ht (1 + t * v) using 1
  · funext y
    unfold radiiForm
    have hh : deriv ((fun z ↦ 1 + t * u z) ∘ ChouWang.arc x y) =
        fun a ↦ t * deriv (u ∘ ChouWang.arc x y) a := by
      funext a
      simp only [Function.comp_def, deriv_const_add, deriv_const_mul_field]
    rw [hh, deriv_const_mul_field]
    simp
    ring
  · funext i
    ring

/-- At one point of the sphere, the residual of (3.2) with constant datum
along the straight line $v_t=1+tv$, $s_t=1+tu$. -/
def ResidualAtOne (k : ℕ) (q : ℝ) (x : Ambient n) (u : Ambient n → ℝ)
    (v t a : ℝ) : Prop :=
  ∃ r : Fin n → ℝ, HasRadii x
    (radiiForm (fun y ↦ 1 + t * u y) (fun _ ↦ 1 + t * v) x) r ∧
    a = speed k r - (1 + t * u x)^q / (1 + t * v)

/-- Linearize (3.2) in the two variables at the unit sphere. We take the directional
derivative from the right to preserve the order of the principal radii. -/
theorem residual_deriv_one (hk0 : k ≠ 0) (hk : k ≤ n)
    {x : Ambient n} {u : Ambient n → ℝ} {v q : ℝ} {r : Fin n → ℝ}
    (hr : HasRadii x (radiiForm u 0 x) r) {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (hφ : ∀ᶠ t in 𝓝[>] (0:ℝ), ResidualAtOne k q x u v t (φ t)) :
    HasDerivWithinAt φ (((∑ i, r i) / n) + 2*v - q*u x) (Ioi 0) 0 := by
  have ha (b : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add 1
  have hd := speed_deriv_one hk0 hk
    (r := fun t i ↦ 1 + t * (r i + v)) (by simp) (fun i ↦ ha (r i + v))
  have hdiv := ((ha (u x)).rpow_const (p := q) (Or.inl (by simp))).fun_div (ha v) (by simp)
  have he := hd.fun_sub hdiv
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zero_mul,
    add_zero, Real.one_rpow, mul_one, one_mul, one_pow, div_one] at he
  rw [show (∑ i, r i) / (n:ℝ) + 2*v - q*u x =
      ((∑ i, r i) + (n:ℝ)*v) / n - (u x * q - v) by field_simp; ring]
  apply he.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [hφ, self_mem_nhdsWithin] with t h ht
    obtain ⟨s,hs,h⟩ := h
    rw [h, hs.unique (hr.at_one ht v)]
  · simpa [speed_const hk hk0 one_pos] using h0

end PrescribedLp
