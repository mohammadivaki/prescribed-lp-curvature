import PrescribedLp.ChouWang
import PrescribedLp.Sphere

/-! # The trace and the extremal principal radii in Proposition 2.3 -/

open scoped InnerProductSpace
open Module

noncomputable section

namespace PrescribedLp

open ChouWang

variable {n k : ℕ} {s v : Ambient n → ℝ} {x u : Ambient n} {r : Fin n → ℝ}

@[simp] theorem radiiForm_neg (s v : Ambient n → ℝ) (x u : Ambient n) :
    radiiForm s v x (-u) = radiiForm s v x u := by
  let f := s ∘ arc x u
  have he : s ∘ arc x (-u) = (fun t => f (-t)) := by
    funext t
    simp [f, arc]
  have hd : deriv (fun t => f (-t)) = (fun t => -deriv f (-t)) :=
    funext (deriv_comp_neg f)
  unfold radiiForm
  rw [he, hd, deriv.fun_neg (f := fun t => deriv f (-t)), deriv_comp_neg, neg_zero, neg_neg]

theorem HasRadii.first_le {Q : Ambient n → ℝ} (hr : HasRadii x Q r)
    (hn : 0 < n) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫_ℝ = 0) :
    r ⟨0, hn⟩ ≤ Q u := by
  obtain ⟨S, hsub, hdim, hS⟩ := (hr ⟨0, hn⟩).1
  have he : S = tang x :=
    Submodule.eq_of_le_of_finrank_le hsub (by rw [tang_dim hx]; simpa using hdim)
  exact hS u (he.symm ▸ mem_tang.mpr hxu) hu

theorem HasRadii.le_last (hr : HasRadii x (radiiForm s v x) r)
    (hn : 0 < n) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫_ℝ = 0) :
    radiiForm s v x u ≤ r ⟨n-1, by omega⟩ := by
  apply (hr _).2
  have hne : u ≠ 0 := by intro hz; simp [hz] at hu
  refine ⟨ℝ ∙ u, (Submodule.span_singleton_le_iff_mem u _).mpr (mem_tang.mpr hxu),
    by rw [finrank_span_singleton hne]; dsimp; omega, ?_⟩
  intro w hw hnw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : |a| = 1 := by simpa [norm_smul, hu] using hnw
  rcases sq_eq_one_iff.mp (show a^2 = 1 by rw [← sq_abs, ha, one_pow]) with ha' | ha'
  · simp [ha']
  · simp [ha']

theorem HasRadii.le_trace (hr : HasRadii x (radiiForm s v x) r)
    (hn : 0 < n) (hpos : ∀ i, 0 ≤ r i) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫_ℝ = 0) :
    radiiForm s v x u ≤ ∑ i, r i :=
  (hr.le_last hn hu hxu).trans <|
    Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ _)

/-- We may take the maximum of the trace in place of the maximum of the
largest principal radius in Lemma 2.1. -/
theorem Prescribed.radiusBounds {p L : ℝ} {f : Ambient n → ℝ}
    (hs : Prescribed k p f s) (hn : 0 < n)
    (htr : ∀ x, ‖x‖ = 1 → ∀ r, HasRadii x (radiiForm s s x) r → ∑ i, r i ≤ L) :
    RadiusBounds s L := by
  intro x u hx hu hxu
  obtain ⟨r, hr, hpos, -⟩ := hs.2.2.2 x hx
  exact ⟨hs.1.2 x u hx hu hxu, (hpos _).le.trans (hr.first_le hn hx hu hxu),
    (hr.le_trace hn (fun i => (hpos i).le) hu hxu).trans (htr x hx r hr)⟩

end PrescribedLp
