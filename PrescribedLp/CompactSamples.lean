import PrescribedLp.MovingData

/-! # Compactness from the first three derivatives of evaluation -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ} {γ : ℝ≥0}
  {z : Z} {τ : Z →L[ℝ] ℝ} {b : Z →L[ℝ] Even n α}

def opMember (n : ℕ) (γ : ℝ≥0) :
    H n γ (Z →L[ℝ] Y) →L[ℝ] Z →L[ℝ] H n γ Y :=
  ((ContinuousLinearMap.compL ℝ Z (H n γ Z) (H n γ Y)).flip HolderSpace.constL) ∘L
    (ContinuousLinearMap.id ℝ (Z →L[ℝ] Y)).compHolder₂

@[simp] theorem opMember_apply (a : H n γ (Z →L[ℝ] Y)) (p : RoundSphere n) (w : Z) :
    opMember n γ a w p = a p w := by simp [opMember]

theorem samples_compact (hα : α < 1)
    (h₂ : ClassOn 1 1 (sample2 ((even n α).subtypeL ∘L b))) : IsCompactOperator b := by
  let c := (even n α).subtypeL ∘L b
  have h₁ : ClassOn 2 1 (sample1 c) := by
    intro x hx
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    exact op_succ zero_lt_one le_rfl ((eventually_ne_nhds hn).mono
      fun _ hy => sample1_deriv c hy) (h₂ _ hx)
  have h₀ : ClassOn 3 1 (sample0 c) := by
    intro x hx
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    exact op_succ zero_lt_one le_rfl ((eventually_ne_nhds hn).mono
      fun _ hy => sample0_deriv c hy) (h₁ _ hx)
  obtain ⟨a₀,he₀⟩ := scalar_lift (u:=sample0 c) le_rfl
    (fun x hx => (h₀ x hx).cont.of_le (by norm_num))
  obtain ⟨a₁,he₁⟩ := scalar_lift (u:=sample1 c) le_rfl
    (fun x hx => (h₁ x hx).cont.of_le (by norm_num))
  obtain ⟨a₂,he₂⟩ := scalar_lift (u:=sample2 c) le_rfl (fun x hx => (h₂ x hx).cont)
  let F : Z →L[ℝ] H n 1 (Jet n) :=
    HolderSpace.prodMkL ∘L (opMember n 1 a₀).prod
      (HolderSpace.prodMkL ∘L (opMember n 1 a₁).prod (opMember n 1 a₂))
  have he : HolderSpace.inclusionL hα.le ∘ F = fun z => (c z).val := by
    funext w
    apply HolderSpace.ext
    intro p
    rw [Function.comp_apply,HolderSpace.inclusionL_apply,jet_at]
    simp only [F,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      HolderSpace.prodMkL_apply,opMember_apply,he₀,he₁,he₂,
      sample0_eq c (point_ne p),sample1_eq c (point_ne p),sample2_eq c (point_ne p)]
  have hc := (HolderSpace.isCompactOperator_inclusionL (X:=RoundSphere n) (Y:=Jet n) hα).comp_clm F
  rw [he] at hc
  have hc' : IsCompactOperator c := hc.codRestrict (fun z => (c z).prop) (space_closed _ _)
  exact hc'.codRestrict (fun z => (b z).prop) (even_closed _ _)

end PrescribedLp.Spherical
