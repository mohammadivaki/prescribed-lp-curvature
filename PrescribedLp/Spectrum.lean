import PrescribedLp.Degree
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Equation (3.4) and the spectrum on the unit sphere
-/

noncomputable section

open MeasureTheory Metric Set Module TauCeti
open scoped Manifold ContDiff

namespace PrescribedLp

abbrev RoundSphere (n : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)

local instance (n : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
  ⟨by simp⟩

variable {n : ℕ}

/-- An affine right-hand side permits the same spectral test for generalized
eigenvectors as for eigenvectors. -/
theorem sphere_affine_eigen_constant (hn : 1 ≤ n) {μ b : ℝ} (hμ : μ < n)
    {u : RoundSphere n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (h : ∀ x, Manifold.laplaceBeltrami (𝓡 n) u x = -μ * u x + b) :
    ∃ d : ℝ, ∀ x, u x = d := by
  by_cases hz : μ = 0
  · have hint := Manifold.integral_laplaceBeltrami_eq_zero hu (HasCompactSupport.of_compactSpace _)
    simp only [h, hz, neg_zero, zero_mul, zero_add, integral_const, smul_eq_mul] at hint
    have hb := (mul_eq_zero.mp hint).resolve_left (measureReal_univ_pos.ne')
    let _ : PreconnectedSpace (RoundSphere n) :=
      Subtype.preconnectedSpace (isPreconnected_sphere
        (show 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n+1))) by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
          exact_mod_cast show 1 < n+1 by omega) _ _)
    obtain ⟨y⟩ := (inferInstance : Nonempty (RoundSphere n))
    exact ⟨u y, fun x ↦ Manifold.apply_eq_of_laplaceBeltrami_eq_zero hu
      (by simp [h, hz, hb]) x y⟩
  let g := fun x ↦ u x + (-b/μ)
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g := hu.add contMDiff_const
  have he (x) : Manifold.laplaceBeltrami (𝓡 n) g x = -μ * g x := by
    unfold g
    rw [ModelWithCorners.laplaceBeltrami_add_const, h]
    field_simp
    ring
  have hg0 : g = 0 := by
    by_contra hne
    obtain ⟨d,hd,_⟩ := eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul hn g hg hne he
    have hd' : d ≠ 0 := fun hdz ↦ hz (by simpa [hdz] using hd)
    have hmono := (strictMono_natCast_mul_add_sub_one hn).monotone
      (show 1 ≤ d from Nat.one_le_iff_ne_zero.mpr hd')
    rw [hd] at hμ
    norm_num at hmono
    linarith
  refine ⟨b/μ, fun x ↦ ?_⟩
  have hx : u x + (-b/μ) = 0 := congrFun hg0 x
  rwa [neg_div, ← sub_eq_add_neg, sub_eq_zero] at hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equation (3.4) implies that the derivative has exactly one eigenvalue
above one, with algebraic multiplicity one, and has no eigenvalue at one. -/
theorem expandingLine_of_eq_3_4 (hn : 1 ≤ n) {c q : ℝ} (hc : 0 < c)
    (hq : 1 < q) (hq' : q < c*n+1)
    (j : E →ₗ[ℝ] (RoundSphere n → ℝ)) (hj : Function.Injective j)
    (hs : ∀ x, ContMDiff (𝓡 n) 𝓘(ℝ) 2 (j x))
    {e : E} (he : ∀ y, j e y = 1) {A : E →L[ℝ] E}
    (h34 : ∀ x y, q * j (A x) y - c*Manifold.laplaceBeltrami (𝓡 n) (j (A x)) y =
      (c*n+1) * j x y) :
    ExpandingLine A e ((c*n+1)/q) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (RoundSphere n))
  have hq0 : 0 < q := by linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have eq_const (x : E) (d : ℝ) (hd : ∀ y, j x y = d) : x = d • e := by
    apply hj
    ext y
    simp [map_smul, he, hd]
  refine ⟨?_, (one_lt_div hq0).mpr hq', ?_, ?_⟩
  · intro h
    simpa [h] using he z
  · have hμ : -q/c < n := by
      rw [div_lt_iff₀ hc]
      linarith [mul_nonneg hn0 hc.le]
    obtain ⟨d,hd⟩ := sphere_affine_eigen_constant hn (b := -(c*n+1)/c) hμ (hs (A e))
      (fun y ↦ by
        have h := h34 e y
        rw [he] at h
        field_simp
        linarith)
    apply eq_const
    intro y
    rw [eq_div_iff hq0.ne']
    have h := h34 e y
    rw [show j (A e) = (fun _ ↦ d) from funext hd, Manifold.laplaceBeltrami_const, he] at h
    rw [hd]
    linarith
  · intro x a b ha hax
    have ha0 : 0 < a := by linarith
    have hca := mul_pos hc ha0
    have hx (y) : j (A x) y = a * j x y + b := by simp [hax, map_smul, he]
    have hμ : (c*n+1-q*a)/(c*a) < n := by
      rw [div_lt_iff₀ hca]
      nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le hn0),
        mul_le_mul_of_nonneg_left ha hq0.le]
    obtain ⟨d,hd⟩ := sphere_affine_eigen_constant hn (b := (c*n+1)*b/(c*a)) hμ (hs (A x))
      (fun y ↦ by
        have h := h34 x y
        field_simp
        linear_combination -a * h + (c*n+1) * hx y)
    refine ⟨(d-b)/a, eq_const _ _ (fun y ↦ ?_)⟩
    rw [eq_div_iff ha0.ne']
    linarith [hd y, hx y]

end PrescribedLp
