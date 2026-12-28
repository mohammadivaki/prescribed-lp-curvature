import PrescribedLp.Height

/-! # Orthogonal invariance of (3.2) -/

open Filter Metric Topology Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open ChouWang

variable {n k : ℕ} {q : ℝ} {v g s : Ambient n → ℝ} {x : Ambient n}
  {Q : Ambient n → ℝ} {r : Fin n → ℝ}

theorem rayBounds_move (A : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (Q : Ambient n → ℝ) (x : Ambient n) (i : Fin n) :
    rayBounds x (Q ∘ A) i ⊆ rayBounds (A x) Q i := by
  rintro c ⟨L,hL,hd,h⟩
  refine ⟨L.map A.toLinearEquiv.toLinearMap,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [mem_tang]
    exact (A.inner_map_map x y).trans (mem_tang.mp (hL hy))
  · rwa [A.toLinearEquiv.finrank_map_eq]
  · rintro _ ⟨y,hy,rfl⟩ ha
    exact h y hy ((A.norm_map y).symm.trans ha)

theorem HasRadii.move (A : Ambient n ≃ₗᵢ[ℝ] Ambient n) (hr : HasRadii (A x) Q r) :
    HasRadii x (Q ∘ A) r := by
  intro i
  have he : rayBounds x (Q ∘ A) i = rayBounds (A x) Q i := by
    refine Subset.antisymm (rayBounds_move A _ _ _) ?_
    have h := rayBounds_move A.symm (Q ∘ A) (A x) i
    have hh : (Q ∘ A) ∘ A.symm = Q := by ext y; simp
    rwa [hh,A.symm_apply_apply] at h
  rw [he]
  exact hr i

theorem arc_move (A : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x y : Ambient n) :
    (s ∘ A) ∘ arc x y = s ∘ arc (A x) (A y) := by
  ext t
  simp [arc]

theorem Regular.move (hs : Regular s) (A : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Regular (s ∘ A) := by
  refine ⟨fun y hy => (hs.1 _ ((A.norm_map y).trans hy)).comp A.continuous.continuousAt,?_⟩
  intro y w hy hw hyw
  rw [arc_move]
  exact hs.2 _ _ ((A.norm_map y).trans hy) ((A.norm_map w).trans hw)
    ((A.inner_map_map y w).trans hyw)

theorem Auxiliary.move (hs : Auxiliary k q v g s) (A : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    Auxiliary k q (v ∘ A) (g ∘ A) (s ∘ A) := by
  refine ⟨hs.1.move A,fun y hy => hs.2.1 _ ((A.norm_map y).trans hy),?_⟩
  intro y hy
  obtain ⟨r,hr,hp,he⟩ := hs.2.2 _ ((A.norm_map y).trans hy)
  refine ⟨r,(hr.move A).congr ?_,hp,he⟩
  intro z _ _
  simp only [Function.comp_apply,radiiForm,arc_move]

theorem Auxiliary.change_data {v' g' : Ambient n → ℝ} (hs : Auxiliary k q v g s)
    (hv : ∀ x, ‖x‖ = 1 → v x = v' x) (hg : ∀ x, ‖x‖ = 1 → g x = g' x) :
    Auxiliary k q v' g' s := by
  refine ⟨hs.1,hs.2.1,fun x hx => ?_⟩
  obtain ⟨r,hr,hp,he⟩ := hs.2.2 _ hx
  refine ⟨r,hr.congr ?_,hp,by rwa [← hv x hx,← hg x hx]⟩
  intro z _ _
  rw [radiiForm,radiiForm,hv x hx]
end PrescribedLp
