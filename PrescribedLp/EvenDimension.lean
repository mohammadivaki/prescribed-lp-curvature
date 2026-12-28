import PrescribedLp.EquivalentNorm

/-! # The even C⁴ space is infinite dimensional -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform Finset Module
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 2200
set_option maxSynthPendingDepth 12
set_option synthInstance.maxSize 5000

/-- For each finite family of distinct slopes we use even polynomials
vanishing on all but one of the corresponding lines. -/
theorem separating_polynomials (hn : 0 < n) (m : ℕ) :
    ∃ (x : Fin m → RoundSphere n) (P : Fin m → Ambient n → ℝ),
      ∀ i, SymmetricData (P i) ∧ EK.Smooth 4 (P i) ∧ P i (x i) ≠ 0 ∧
        ∀ j, i ≠ j → P i (x j) = 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let l : Fin (n+1) := ⟨1,by omega⟩
  have hl : l ≠ 0 := by intro h; exact one_ne_zero (congrArg Fin.val h)
  let a := e 0
  let b := e l
  let v (i : Fin m) := a + (i.val:ℝ) • b
  have ha (i : Fin m) : ⟪a,v i⟫ = 1 := by
    simp [v,a,b,e,inner_add_right,hl.symm]
  have hb (i : Fin m) : ⟪b,v i⟫ = (i.val:ℝ) := by
    simp [v,a,b,e,inner_add_right,hl]
  have hv (i : Fin m) : v i ≠ 0 := by
    intro he
    simpa [he] using ha i
  let x (i : Fin m) : RoundSphere n := ⟨‖v i‖⁻¹ • v i,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (hv i))⟩
  let L (i : Fin m) (y : Ambient n) := ⟪b,y⟫ - (i.val:ℝ) * ⟪a,y⟫
  have he (i j : Fin m) : L i (x j) = ‖v j‖⁻¹ * ((j.val:ℝ) - i.val) := by
    simp only [L,x,real_inner_smul_right,ha,hb]
    ring
  let P (i : Fin m) (y : Ambient n) := ∏ j ∈ univ.erase i, (L j y)^2
  refine ⟨x,P,fun i => ⟨?_,?_,?_,?_⟩⟩
  · intro y _
    apply Finset.prod_congr rfl
    intro j _
    have h : L j (-y) = -L j y := by simp [L]; ring
    rw [h,neg_sq]
  · intro y _
    refine contDiffAt_prod (f := fun j y => L j y ^ 2) fun j _ => ?_
    exact ((contDiffAt_const.inner ℝ contDiffAt_id).sub
      (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).pow _
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [he]
    have hne : (i.val:ℝ) ≠ j.val := by
      exact_mod_cast (show i.val ≠ j.val from fun h =>
        (Finset.mem_erase.mp hj).1 (Fin.ext h.symm))
    exact pow_ne_zero _ (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv i)))
      (sub_ne_zero.mpr hne))
  · intro j hij
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
    simp [he]

theorem infinite_dimension (hn : 0 < n) (hα : α ≤ 1) :
    ¬ FiniteDimensional ℝ (C4 n α) := by
  intro hfin
  let m := Module.finrank ℝ (C4 n α) + 1
  obtain ⟨x,P,hP⟩ := separating_polynomials hn m
  choose v hv using fun i => four_of_even hα (hP i).1 (hP i).2.1
  have hlin : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have h := congrArg (eval4 α (x i)) hg
    rw [map_sum,map_zero,Finset.sum_eq_single i] at h
    · rw [map_smul,smul_eq_mul,eval4_eq,hv] at h
      exact (mul_eq_zero.mp h).resolve_right (hP i).2.2.1
    · intro j _ hji
      rw [map_smul,eval4_eq,hv,(hP j).2.2.2 i hji,smul_zero]
    · simp
  have hd := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hd
  exact Nat.not_succ_le_self _ hd

end PrescribedLp.Spherical
