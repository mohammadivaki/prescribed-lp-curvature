import PrescribedLp.Height
import PrescribedLp.ChouWang

/-! # The ellipse of Lemma 2.1

We compare support functions. Choose a radial direction q of maximum
support as the long axis. In each plane through q the competing ellipse
has squared semiaxes A and B. Increase B from r²/4 until first contact.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {n : ℕ} {h : Ambient n → ℝ} {p q x v : Ambient n}
  {A B L : ℝ}

set_option maxHeartbeats 580000

/-- The square of the support function in a unit direction x. -/
def ellipse (q : Ambient n) (A B : ℝ) (x : Ambient n) := B + (A-B)*⟪q,x⟫^2

theorem ellipse_cont (q : Ambient n) (A B : ℝ) : Continuous (ellipse q A B) := by
  unfold ellipse
  fun_prop

theorem axis_bound (hτ : RadiusBounds h L) (he : SymmetricData h) (hq : ‖q‖ = 1)
    (ht : ∃ v, ‖v‖ = 1 ∧ ⟪q,v⟫ = 0) (hm : ∀ x, ‖x‖ = 1 → h x ≤ h q)
    (hx : ‖x‖ = 1) : h q ^ 2 * ⟪q,x⟫^2 ≤ h x ^ 2 := by
  have hh := hτ.compare hq ht hm hx
  have hl := hτ.compare hq ht hm (show ‖-x‖ = 1 by simpa)
  rw [inner_neg_right,he x hx,mul_neg] at hl
  rw [← mul_pow]
  exact sq_le_sq.mpr ((abs_le.mpr ⟨neg_le.mp hl,hh⟩).trans (le_abs_self _))

theorem contact (hh : ∀ x, ‖x‖ = 1 → ContinuousAt h x)
    (hp : ‖p‖ = 1) (hr : 0 < h p) (hm : ∀ x, ‖x‖ = 1 → h p ≤ h x)
    (ha : h p ^ 2 < A) (hl : ∀ x, ‖x‖ = 1 → 4*A*⟪q,x⟫^2 ≤ h x ^ 2) :
    ∃ B ∈ Icc (h p ^ 2 / 4) (h p ^ 2), ∃ x, ‖x‖ = 1 ∧ ellipse q A B x = h x ^ 2 ∧
      ∀ y, ‖y‖ = 1 → ellipse q A B y ≤ h y ^ 2 := by
  let I := Icc (h p ^ 2 / 4) (h p ^ 2)
  let W := {b : ℝ | ∀ y, ‖y‖ = 1 → ellipse q A b y ≤ h y ^ 2}
  have hw : IsClosed W := by
    unfold W
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by unfold ellipse; fun_prop) continuous_const
  have hc : IsCompact (I ∩ W) := isCompact_Icc.inter_right hw
  have hi : h p ^ 2 / 4 ∈ I ∩ W := by
    refine ⟨⟨le_rfl,by nlinarith⟩,fun y hy => ?_⟩
    unfold ellipse
    have hu := (sq_le_sq₀ hr.le (hr.trans_le (hm y hy)).le).mpr (hm y hy)
    nlinarith only [hl y hy,hu,mul_nonneg (sq_nonneg (h p)) (sq_nonneg ⟪q,y⟫),
      sq_nonneg (h y)]
  obtain ⟨B,hB,hmax⟩ := hc.exists_isMaxOn ⟨_,hi⟩ (continuous_id.continuousOn)
  let D (x : Ambient n) := h x ^ 2 - ellipse q A B x
  obtain ⟨x,hx,hmin⟩ := sphere_min (f:=D) (fun y hy =>
    ((hh y hy).pow 2).sub (ellipse_cont q A B).continuousAt)
  refine ⟨B,hB.1,x,hx,?_,hB.2⟩
  apply le_antisymm (hB.2 _ hx)
  by_contra! hbad
  have hd : 0 < D x := sub_pos.mpr hbad
  have hb : B < h p ^ 2 := by
    have h₀ : 0 ≤ (A-B) * ⟪q,p⟫^2 :=
      mul_nonneg (sub_nonneg.mpr (hB.1.2.trans ha.le)) (sq_nonneg _)
    have h₁ := hd.trans_le (hmin _ hp)
    unfold D ellipse at h₁
    linarith
  let b := min (h p ^ 2) (B + D x)
  have he : B < b := lt_min hb (lt_add_of_pos_right _ hd)
  apply (not_le.mpr he)
  apply hmax (a:=b)
  refine ⟨⟨hB.1.1.trans he.le,min_le_left _ _⟩,fun y hy => ?_⟩
  have h₁ : b ≤ B + D x := min_le_right _ _
  have h₂ : D x ≤ h y ^ 2 - ellipse q A B y := hmin y hy
  unfold ellipse at h₂ ⊢
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr he.le) (sq_nonneg ⟪q,y⟫)]

end PrescribedLp.ChouWang
