import PrescribedLp.Blend

/-!
# The logarithmic fixed point map on p. 11

The admissible solutions of (3.2) determine this map uniquely on the
sphere. The transformations of the data and of the unknown are evaluated
only on the sphere.
-/

noncomputable section

open Set

namespace PrescribedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {q : ℝ} {j : E →ₗ[ℝ] (Ambient n → ℝ)}
    {g : Ambient n → ℝ} {H : ℝ → E → E}

/-- The fixed point map $H_t(w)=\log s_t$ of the proof of Theorem 1.1. -/
def LogSolutionMap (k : ℕ) (q : ℝ) (g : Ambient n → ℝ) (j : E →ₗ[ℝ] (Ambient n → ℝ))
    (H : ℝ → E → E) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ w, ∃ s, Auxiliary k q (Real.exp ∘ j w) (blend g t) s ∧
    ∀ x, ‖x‖ = 1 → Real.log (s x) = j (H t w) x

theorem Auxiliary.replace_v {u v s : Ambient n → ℝ} (h : Auxiliary k q v g s)
    (hu : ∀ x, ‖x‖ = 1 → u x = v x) : Auxiliary k q u g s := by
  refine ⟨h.1,h.2.1,fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hp, he⟩ := h.2.2 x hx
  refine ⟨r,hr.congr ?_,hp,?_⟩
  · intros
    simp [radiiForm,hu x hx]
  · rwa [hu x hx]

namespace LogSolutionMap

variable (h : LogSolutionMap k q g j H)
include h

theorem fixed {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {w : E} (hw : H t w = w) :
    ∃ s, Auxiliary k q s (blend g t) s ∧ ∀ x, ‖x‖ = 1 → Real.log (s x) = j w x := by
  obtain ⟨s,hs,he⟩ := h t ht w
  rw [hw] at he
  refine ⟨s,hs.replace_v ?_,he⟩
  intro x hx
  simp [← he x hx,Real.exp_log (hs.2.1 x hx)]

theorem initial (hk0 : k ≠ 0) (hk : k ≤ n) (hq : 0 < q)
    (hj : Function.Injective (restrictSphere j)) : H 0 0 = 0 := by
  obtain ⟨s,hs,he⟩ := h 0 (left_mem_Icc.mpr zero_le_one) 0
  have hs' : Auxiliary k q (fun _ ↦ 1) (fun _ ↦ 1) s := by
    simpa [Function.comp_def] using hs
  have hun := hs'.unique (auxiliary_start hk0 hk q) hk hq
    (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos)
  apply hj
  ext x
  change j (H 0 0) x = j 0 x
  rw [← he x (norm_sphere_point x), hun x (norm_sphere_point x)]
  simp

theorem prescribed {p : ℝ} {f : Ambient n → ℝ} (hk0 : k ≠ 0) (hk : k ≤ n)
    (hf : Positive f) (hg : g = rootDatum k f) (hq : q = exponent k p)
    {w : E} (hw : H 1 w = w) (heven : SymmetricData (j w)) :
    ∃ s, Prescribed k p f s := by
  obtain ⟨s,hs,he⟩ := h 1 (right_mem_Icc.mpr zero_le_one) w
  rw [blend_one,hg,hq] at hs
  rw [hw] at he
  exact ⟨s,prescribed_of_log_fixed hk0 hk hf heven hs he⟩

end LogSolutionMap

end PrescribedLp
