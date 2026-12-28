import PrescribedLp.GradientSpectrum

/-! # The eigenvalues of the Newton transformations -/

open Finset
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Isotropic

variable {n : ℕ} {j : ℕ}

def weight (j : ℕ) (r : Fin n → ℝ) (i : Fin n) :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard j with i ∉ I, ∏ a ∈ I, r a

@[simp] theorem weight_zero (r : Fin n → ℝ) (i : Fin n) : weight 0 r i = 1 := by
  simp [weight,sum_filter]

theorem weight_erase (j : ℕ) (r : Fin n → ℝ) (i : Fin n) :
    (∑ I ∈ (univ : Finset (Fin n)).powersetCard (j+1) with i ∈ I,
      ∏ a ∈ I.erase i, r a) = weight j r i := by
  unfold weight
  refine sum_nbij' (fun I => I.erase i) (fun I => insert i I) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro I hI
    obtain ⟨hI,hi⟩ := mem_filter.mp hI
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_erase_of_mem hi, (mem_powersetCard.mp hI).2]; omega⟩,notMem_erase _ _⟩
  · intro I hI
    obtain ⟨hI,hi⟩ := mem_filter.mp hI
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_insert_of_notMem hi, (mem_powersetCard.mp hI).2]⟩, mem_insert_self _ _⟩
  · exact fun _ hI => insert_erase (mem_filter.mp hI).2
  · exact fun _ hI => erase_insert (mem_filter.mp hI).2

theorem weight_mul (j : ℕ) (r : Fin n → ℝ) (i : Fin n) :
    weight j r i * r i = ∑ I ∈ (univ : Finset (Fin n)).powersetCard (j+1)
      with i ∈ I, ∏ a ∈ I, r a := by
  rw [← weight_erase, sum_mul]
  exact sum_congr rfl fun I hI => prod_erase_mul _ _ (mem_filter.mp hI).2

theorem weight_succ (j : ℕ) (r : Fin n → ℝ) (i : Fin n) :
    weight (j+1) r i = elem (j+1) r - weight j r i * r i := by
  rw [weight_mul, eq_sub_iff_add_eq, add_comm, weight, sum_filter_add_sum_filter_not]
  rfl

theorem weight_euler (j : ℕ) (r : Fin n → ℝ) :
    ∑ i, weight j r i * r i = (j+1 : ℝ) * elem (j+1) r := by
  simp_rw [weight_mul, sum_filter]
  rw [sum_comm, elem, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hI).2]
  simp

theorem weight_sum (j : ℕ) (hj : j ≤ n) (r : Fin n → ℝ) :
    ∑ i, weight j r i = ((n:ℝ)-j) * elem j r := by
  simp_rw [weight, sum_filter, ← Finset.mem_compl]
  rw [sum_comm, elem, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
    (mem_powersetCard.mp hI).2, Nat.cast_sub hj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r : Fin n → E → ℝ}

theorem differentiable_elem (hr : ∀ i, DifferentiableAt ℝ (r i) x) (j : ℕ) :
    DifferentiableAt ℝ (fun y => elem j (fun i => r i y)) x := by
  unfold elem
  exact DifferentiableAt.fun_sum fun I _ => (HasFDerivAt.finsetProd (g := r) fun i _ => (hr i).hasFDerivAt).differentiableAt

theorem clm_sum_apply {ι : Type*} (I : Finset ι) (f : ι → E →L[ℝ] ℝ) (u : E) :
    (∑ i ∈ I, f i) u = ∑ i ∈ I, f i u := map_sum (ContinuousLinearMap.apply ℝ ℝ u) f I

theorem derivative_elem (hr : ∀ i, DifferentiableAt ℝ (r i) x) (j : ℕ) (u : E) :
    fderiv ℝ (fun y => elem (j+1) (fun i => r i y)) x u =
    ∑ i, weight j (fun a => r a x) i * fderiv ℝ (r i) x u := by
  unfold elem
  rw [fderiv_fun_sum (A := fun I y => ∏ i ∈ I, r i y) (fun _ _ =>
    (HasFDerivAt.finsetProd (g := r) fun i _ => (hr i).hasFDerivAt).differentiableAt), clm_sum_apply]
  simp_rw [← weight_erase j, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [fderiv_finsetProd (fun i _ => hr i), clm_sum_apply,
    sum_ite_mem (f := fun i => (∏ a ∈ I.erase i, r a x) * fderiv ℝ (r i) x u), univ_inter]
  rfl

end PrescribedLp.Isotropic
