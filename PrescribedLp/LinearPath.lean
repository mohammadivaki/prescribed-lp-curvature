import PrescribedLp.LinearEstimate

/-! # The method of continuity for the linear equation -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Spherical

variable {α : ℝ≥0} {n : ℕ} {S T : Lin n α} {t : ℝ}

theorem matrix_mix (a b : Coef n α) (t : ℝ) :
    matrix ((1-t) • a + t • b) = fun p => t • matrix b p + (1-t) • matrix a p := by
  ext p i j
  simp [matrix,add_comm]

theorem contract_mix (A B : EK.Mat n) (Q : Hess n) (t : ℝ) :
    contract (t • B + (1-t) • A) Q = t * contract B Q + (1-t) * contract A Q := by
  simp only [contract,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem Elliptic.mix (hS : Elliptic S) (hT : Elliptic T) (ht : t ∈ Icc (0:ℝ) 1) :
    Elliptic ((1-t) • S + t • T) := by
  obtain ⟨a,c,ha⟩ := hS
  obtain ⟨b,d,hb⟩ := hT
  refine ⟨(1-t) • a + t • b,(1-t) • c + t • d,?_,?_,?_,?_⟩
  · intro u p
    rw [matrix_mix,contract_mix]
    simp only [add_apply,smul_apply,HolderSpace.add_apply,
      HolderSpace.smul_apply,smul_eq_mul,ha.equation,hb.equation]
    ring
  · intro p
    simp only [HolderSpace.add_apply,HolderSpace.smul_apply,smul_eq_mul]
    rcases ht.1.eq_or_lt with he | he
    · simp [← he, ha.positive p]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ha.positive p).le)
      (mul_pos he (hb.positive p))
  · intro p Q hQ
    rw [matrix_mix,contract_mix]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.1 (hb.monotone p Q hQ))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (ha.monotone p Q hQ))
  · obtain ⟨l,L,hA⟩ := ha.elliptic
    obtain ⟨m,M,hB⟩ := hb.elliptic
    have hl := lt_min hA.pos hB.pos
    have eA := hA.mono_constants hl (min_le_left _ _) (le_max_left L M)
    have eB := hB.mono_constants hl (min_le_right _ _) (le_max_right L M)
    rw [matrix_mix]
    exact ⟨_,_,eB.smul_add_one_sub_smul eA (χ:=fun _ => t) (fun _ => ht) (by simp)⟩

/-- Invertibility propagates between any two operators in this class. -/
theorem Elliptic.invertible_of (hT : Elliptic T) (hα : 0 < α) (hα' : α < 1)
    (hS : Elliptic S) (hs : Function.Surjective S) : T.IsInvertible := by
  let L : ℝ → Lin n α := fun r => (1-r) • S + r • T
  have hc : ContinuousOn L (Icc 0 1) := by unfold L; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hc (fun r hr => by
    obtain ⟨c,_,hb⟩ := (hS.mix hT hr).bound hα hα'
    exact ⟨c,hb⟩)
  have he : Function.Surjective (L 0) := by simpa [L]
  have hi := isPreconnected_Icc.isInvertible_of_forall_norm_le hc hC
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) he
  simpa [L] using hi

end PrescribedLp.Spherical
