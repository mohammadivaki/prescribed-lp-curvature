import PrescribedLp.Maclaurin

/-!
# Uniqueness for the constant datum at the initial parameter

We compare the integrands in the Minkowski integral identities of
orders zero and k.
-/

noncomputable section

namespace PrescribedLp

variable {n k : ℕ} {r : Fin n → ℝ} {a q : ℝ}

/-- The normalized elementary symmetric functions of the curvatures. -/
def normCurvature (k : ℕ) (r : Fin n → ℝ) : ℝ := curvature k r / (n.choose k:ℝ)

theorem normCurvature_pos (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    0 < normCurvature k r := div_pos (curvature_pos hk hr) (choose_pos hk)

theorem normCurvature_maclaurin {l : ℕ} (hkl : k ≤ l) (hr : ∀ i, 0 < r i) :
    normCurvature l r ^ k ≤ normCurvature k r ^ l := by
  let c := fun i ↦ (r i)⁻¹
  have hm := Multiset.esymm_div_choose_pow_le_pow_of_nonneg
    ((Finset.univ : Finset (Fin n)).val.map c) hkl (by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
      exact (inv_pos.mpr (hr i)).le)
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    Finset.esymm_map_val] at hm
  exact hm

theorem normCurvature_speed (hk0 : k ≠ 0) (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    normCurvature k r = (speed k r ^ k)⁻¹ := by
  rw [speed_pow hk hk0 hr,inv_div,normCurvature]

theorem speed_comparisons (hk0 : k ≠ 0) (hk : k < n) (hr : ∀ i, 0 < r i) :
    (speed k r)⁻¹ ≤ normCurvature 1 r ∧
    normCurvature (k+1) r ≤ normCurvature k r * (speed k r)⁻¹ := by
  have hp := speed_pos hk.le hr
  have he : (speed k r)⁻¹ ^ k = normCurvature k r := by
    rw [inv_pow,normCurvature_speed hk0 hk.le hr]
  constructor
  · apply (pow_le_pow_iff_left₀ (inv_pos.mpr hp).le
      (normCurvature_pos (by omega : 1 ≤ n) hr).le hk0).mp
    rw [he, ← pow_one (normCurvature k r)]
    exact normCurvature_maclaurin (by omega) hr
  · apply (pow_le_pow_iff_left₀ (normCurvature_pos hk hr).le
      (mul_pos (normCurvature_pos hk.le hr) (inv_pos.mpr hp)).le hk0).mp
    rw [mul_pow,he,← pow_succ]
    exact normCurvature_maclaurin (by omega) hr

/-- The difference of the normalized Minkowski integrands is nonnegative.
Strict inequality holds wherever the support function differs from one. -/
theorem rigidity_integrand (hk0 : k ≠ 0) (hk : k < n) (hr : ∀ i, 0 < r i)
    (ha : 0 < a) (hq : 1 < q) (hq' : q < 2) (he : speed k r = a^q / a) :
    let b := (a * normCurvature 1 r - 1) -
      (a * normCurvature (k+1) r - normCurvature k r)
    0 ≤ b ∧ (b = 0 → a = 1) := by
  obtain ⟨h₁,h₂⟩ := speed_comparisons hk0 hk hr
  let F := speed k r
  have hF : 0 < F := speed_pos hk.le hr
  have hb : (a/F - 1) * (1 - normCurvature k r) ≤
      (a * normCurvature 1 r - 1) - (a * normCurvature (k+1) r - normCurvature k r) := by
    rw [div_eq_mul_inv]
    unfold F
    linarith [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₂ ha.le]
  have hF' : F = a ^ (q-1) := by rw [Real.rpow_sub_one ha.ne']; exact he
  by_cases ha' : a = 1
  · exact ⟨(by simpa [ha', show F = 1 by rw [hF',ha',Real.one_rpow]] using hb),fun _ ↦ ha'⟩
  have hpos : 0 < (a/F - 1) * (1 - normCurvature k r) := by
    rw [normCurvature_speed hk0 hk.le hr]
    rcases lt_or_gt_of_ne ha' with hl|hl
    · have hlt : F < 1 := hF'.trans_lt (Real.rpow_lt_one ha.le hl (by linarith))
      have hfa : a < F := by
        rw [hF']
        exact (Real.rpow_one a).symm.trans_lt
          (Real.rpow_lt_rpow_of_exponent_gt ha hl (by linarith : q-1 < 1))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ((div_lt_one hF).mpr hfa))
        (sub_neg.mpr ((one_lt_inv₀ (pow_pos hF _)).mpr (pow_lt_one₀ hF.le hlt hk0)))
    · have hlt : 1 < F := hF'.symm ▸ Real.one_lt_rpow hl (by linarith)
      have hfa : F < a := by
        rw [hF']
        exact (Real.rpow_lt_rpow_of_exponent_lt hl (by linarith : q-1 < 1)).trans_eq (Real.rpow_one a)
      exact mul_pos (sub_pos.mpr ((one_lt_div hF).mpr hfa))
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hlt hk0)))
  exact ⟨(hpos.trans_le hb).le,fun h ↦ False.elim ((hpos.trans_le hb).ne h.symm)⟩

end PrescribedLp
