import PrescribedLp.Concavity
import PrescribedLp.Sphere
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Uniform ellipticity and comparison of tangent planes at two normals -/

open Finset Matrix Set
noncomputable section
namespace PrescribedLp.EK

variable {n k : ℕ} {a b : Fin n → ℝ} {M z d : ℝ}

theorem weight_continuous (hk : k ≤ n) (ha : ∀ i, 0 < a i) (i : Fin n) :
    ContinuousAt (fun r => speedWeight k r i) a := by
  have inv (i : Fin n) : ContinuousAt (fun r : Fin n → ℝ => (r i)⁻¹) a :=
    (continuous_apply i).continuousAt.inv₀ (ha i).ne'
  have prod (I : Finset (Fin n)) :
      ContinuousAt (fun r : Fin n → ℝ => ∏ j ∈ I, (r j)⁻¹) a :=
    tendsto_finsetProd _ fun j _ => inv j
  have hC : ContinuousAt (curvature k) a :=
    tendsto_finsetSum ((Finset.univ : Finset (Fin n)).powersetCard k) fun I _ => prod I
  have hc := (curvature_pos hk ha).ne'
  have hF : ContinuousAt (speed k) a :=
    (continuousAt_const.div hC hc).rpow_const (Or.inr (by positivity))
  apply (hF.div_const _).mul
  apply ContinuousAt.div _ hC hc
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro I _
  by_cases h : i ∈ I
  · simp only [h, ite_true]
    exact (prod I).div (continuous_apply i).continuousAt (ha i).ne'
  · simp only [h, ite_false]
    exact continuousAt_const

set_option maxHeartbeats 480000 in
/-- The two constants apply simultaneously to all diagonal entries of the
linearization and to the radial entry 1. -/
theorem weight_bounds (hk0 : 0 < k) (hk : k ≤ n) (hM : 1 ≤ M) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ 1 ∧ 1 ≤ L ∧ ∀ r : Fin n → ℝ,
      (∀ i, 1/M ≤ r i ∧ r i ≤ M) → ∀ i, speedWeight k r i ∈ Icc l L := by
  let K := Icc (fun _ : Fin n => 1/M) (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  have hm := zero_lt_one.trans_le hM
  have he : K.Nonempty :=
    ⟨fun _ => 1, fun _ => (div_le_iff₀ hm).mpr (by simpa using hM),fun _ => hM⟩
  have hp (r : Fin n → ℝ) (h : r ∈ K) (i : Fin n) : 0 < r i :=
    (one_div_pos.mpr hm).trans_le (h.1 i)
  have hc (i : Fin n) : ContinuousOn (fun r => speedWeight k r i) K :=
    fun r hr => (weight_continuous hk (hp r hr) i).continuousWithinAt
  choose p hp' hmin using fun i => hK.exists_isMinOn he (hc i)
  choose q _ hmax using fun i => hK.exists_isMaxOn he (hc i)
  let l (i : Fin n) := speedWeight k (p i) i
  let L (i : Fin n) := speedWeight k (q i) i
  have hn : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,hk0.trans_le hk⟩, Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ l hn
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ L hn
  have hpos : 0 < l i := speedWeight_pos hk0 hk (hp (p i) (hp' i)) i
  refine ⟨min 1 (l i), max 1 (L j),lt_min one_pos hpos,min_le_left _ _,
    le_max_left _ _,fun r hr a => ?_⟩
  have hr' : r ∈ K := ⟨fun t => (hr t).1,fun t => (hr t).2⟩
  exact ⟨(min_le_right _ _).trans ((hi a (Finset.mem_univ _)).trans (hmin a hr')),
    (hmax a hr').trans ((hj a (Finset.mem_univ _)).trans (le_max_right _ _))⟩

/-- A nonnegative square matrix whose row and column sums are at most
one can be completed by adding a nonnegative matrix. -/
theorem complete_matrix (P : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j ≤ 1) (hc : ∀ j, ∑ i, P i j ≤ 1) :
    ∃ Q ∈ doublyStochastic ℝ (Fin n), ∀ i j, P i j ≤ Q i j := by
  let u := fun i => 1 - ∑ j, P i j
  let v := fun j => 1 - ∑ i, P i j
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (hr i)
  have hv (j) : 0 ≤ v j := sub_nonneg.mpr (hc j)
  have he : ∑ i, u i = ∑ j, v j := by
    simp only [u,v,sum_sub_distrib]
    rw [sum_comm]
  let m := ∑ i, u i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hu i
  let Q := Matrix.of (fun i j => P i j + u i * v j / m)
  have hle (i j) : P i j ≤ Q i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (hu i) (hv j)) hm)
  refine ⟨Q,mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j => (hp i j).trans (hle i j),?_,?_⟩,hle⟩
  · intro i
    simp only [Q, Matrix.of_apply, sum_add_distrib, ← sum_div, ← mul_sum, ← he]
    change (∑ j, P i j) + u i * m / m = 1
    rcases hm.eq_or_lt with hz | h
    · have h₀ : u i ≤ m := single_le_sum (fun j _ => hu j) (mem_univ i)
      have := le_antisymm (h₀.trans hz.ge) (hu i)
      rw [this,zero_mul,zero_div,add_zero]
      exact (sub_eq_zero.mp this).symm
    rw [mul_div_cancel_right₀ _ h.ne']
    exact add_sub_cancel _ _
  · intro j
    simp only [Q,Matrix.of_apply,sum_add_distrib,← sum_div,← sum_mul]
    change (∑ i, P i j) + m * v j / m = 1
    rcases hm.eq_or_lt with hz | h
    · have h₀ : v j ≤ m := (single_le_sum (fun i _ => hv i) (mem_univ j)).trans_eq he.symm
      have := le_antisymm (h₀.trans hz.ge) (hv j)
      rw [this,mul_zero,zero_div,add_zero]
      exact (sub_eq_zero.mp this).symm
    rw [mul_div_cancel_left₀ _ h.ne']
    exact add_sub_cancel _ _

/-- Completing the change-of-frame matrix introduces an error of order d².
The normal components of both frames have absolute value at most d. -/
theorem plane_compare (hk0 : 0 < k) (hk : k ≤ n)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hM : 0 ≤ M) (hu : ∀ j, b j + z ≤ M)
    (P : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j ≤ 1) (hc : ∀ j, ∑ i, P i j ≤ 1)
    (he : ∀ i, 1 - ∑ j, P i j ≤ d^2) :
    speed k b + (∑ i, speedWeight k a i) * z -
      (∑ i, speedWeight k a i) * (M * d^2) ≤
      ∑ i, speedWeight k a i * (∑ j, P i j * (b j + z)) := by
  obtain ⟨Q,hQ,hPQ⟩ := complete_matrix P hp hr hc
  have hh (i : Fin n) : (Q *ᵥ b) i + z - M * d^2 ≤ ∑ j, P i j * (b j + z) := by
    have hrow := (mem_doublyStochastic_iff_sum.mp hQ).2.1 i
    have H := sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hu j) (sub_nonneg.mpr (hPQ i j)))
    have HH : (Q *ᵥ b) i + z = ∑ j, Q i j * (b j + z) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hrow, one_mul]
      rfl
    rw [HH,sub_le_comm,← sum_sub_distrib]
    simp only [sub_mul,sum_sub_distrib] at H
    rw [sum_sub_distrib]
    apply H.trans
    rw [← sum_mul, ← sum_mul,hrow, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (he i) hM]
  calc
    _ ≤ (∑ i, speedWeight k a i * (Q *ᵥ b) i) + (∑ i, speedWeight k a i)*z -
        (∑ i, speedWeight k a i)*(M*d^2) :=
      sub_le_sub (add_le_add (speed_support_frame hk0 hk ha hb hQ) le_rfl) le_rfl
    _ = ∑ i, speedWeight k a i * ((Q *ᵥ b) i + z - M*d^2) := by
      simp only [sum_mul,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hh i) (speedWeight_pos hk0 hk ha i).le

end PrescribedLp.EK
