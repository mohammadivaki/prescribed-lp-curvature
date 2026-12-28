import PrescribedLp.Higher

/-! # Realization of Hölder functions and their first two derivatives -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {a : Pair n α} {q : ℝ} {u w : C2 n α} {v g : Ambient n → ℝ}


variable {s : Ambient n → ℝ} {γ : ℝ≥0}

theorem ClassOn.jet (h : ClassOn 2 α s) (hα : α ≤ 1) : ClassOn 0 α (data s) := by
  have hh : (α:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα
  intro x hx
  have h₀ := h x hx
  have h₁ := (show HolderRegularAt (1+1) α s x from h₀).deriv
  have h₂ := (show HolderRegularAt (0+1) α (fderiv ℝ s) x from h₁).deriv
  exact (HolderRegularAt.of_contDiff hh (m:=0) (h₀.cont.of_le (by norm_num))).prod
    ((HolderRegularAt.of_contDiff hh (m:=0) (h₁.cont.of_le (by simp))).prod h₂)

theorem normalized_ray (h : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 s x) :
    Ray (s ∘ NormedSpace.normalize) := by
  refine ⟨fun a ha x => by simp [NormedSpace.normalize_smul_of_pos ha],?_⟩
  intro x hx
  exact (h _ (NormedSpace.norm_normalize hx)).comp (f:=NormedSpace.normalize) x
    (((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)

theorem ClassOn.normalize (h : ClassOn m α s) (hα : 0 < α) (hα' : α ≤ 1) :
    ClassOn m α (s ∘ NormedSpace.normalize) := by
  intro x hx
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  have hr : ContDiffAt ℝ ((m:WithTop ℕ∞)+1) NormedSpace.normalize x :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  exact (h _ (NormedSpace.norm_normalize hn)).comp (NNReal.coe_pos.mpr hα)
    (NNReal.coe_le_coe.mpr hα') (HolderRegularAt.of_contDiff (NNReal.coe_le_coe.mpr hα') hr)
      (Or.inr (hr.of_le (by simp)))

theorem ClassOn.realize (h : ClassOn 2 α s) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ u : C2 n α, ∀ p : RoundSphere n, lift u p = s p := by
  have hr := normalized_ray (s:=s) fun x hx => (h x hx).cont
  obtain ⟨K,hK⟩ := sphere_holder ((h.normalize hα hα').jet hα')
  obtain ⟨u,hu⟩ := hr.exists_lift hα hK
  exact ⟨u,fun p => by rw [hu _ (point_ne p),Function.comp_apply,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_sphere_point p)]⟩

theorem ClassOn.matches (hv : ClassOn (m+1) β v) (hg : ClassOn (m+1) β g) (hα' : α ≤ 1) :
    ∃ a : Pair n α, Matches a v g := by
  obtain ⟨v',hv'⟩ := scalar_lift (u:=v) hα' fun x hx => (hv x hx).cont.of_le (by simp)
  obtain ⟨g',hg'⟩ := scalar_lift (u:=g) hα' fun x hx => (hg x hx).cont.of_le (by simp)
  exact ⟨(v',g'),hv',hg'⟩

theorem regularity_of_solution {u : C2 n γ} (hu : Auxiliary k q v g (lift u))
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q) (hv : Positive v) (hg : Positive g)
    (hα : 0 < α) (hαγ : α ≤ γ) (hαβ : α < β) (hβ : β ≤ 1)
    (hv' : ClassOn (m+1) β v) (hg' : ClassOn (m+1) β g) :
    ClassOn (m+3) ((β:ℝ)-α) (lift u) := by
  obtain ⟨a,ha⟩ := hv'.matches hg' (hαβ.le.trans hβ)
  have he := ha.solves (u:=inclusion hαγ u) (hk0.trans_le hk) hk (hαβ.le.trans hβ)
    hv hg hu (fun _ => by rw [inclusion_lift])
  simpa only [inclusion_lift] using he.regularity hk0 hk hq hα hαβ hβ ha hv' hg'

theorem fourth_of_solution {u : C2 n γ} (hu : Auxiliary k q v g (lift u))
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q) (hv : Positive v) (hg : Positive g)
    (hγ : 0 < γ) (hβ : 0 < β) (hβ' : β ≤ 1) (hv' : ClassOn 2 β v) (hg' : ClassOn 2 β g) :
    ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 4 (lift u) x := by
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min hγ hβ)
  have hh := regularity_of_solution (m:=1) hu hk0 hk hq hv hg hα
    (hα'.le.trans (min_le_left _ _)) (hα'.trans_le (min_le_right _ _)) hβ' hv' hg'
  exact fun x hx => (hh x hx).cont

end PrescribedLp.Spherical
