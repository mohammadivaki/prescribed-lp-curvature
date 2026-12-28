import PrescribedLp.GradientHolder

/-!
# The geometric statement of Theorem 1.1 and the round solution

The boundary is of class C^{ℓ+1,α}. In the normal parametrization the
position and the local Gauss maps are of class C^ℓ.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient

variable {n k ℓ : ℕ} {p : ℝ} {f s : Ambient n → ℝ}

/-- The properties of the hypersurface of Theorem 1.1, including (1.1)
in terms of the eigenvalues of the derivative of the outward normal. -/
def HypersurfaceSolution (k : ℕ) (p : ℝ) (f s : Ambient n → ℝ) (ℓ : ℕ) : Prop :=
  GeometricSolution k p f s ℓ ∧
  ∀ α : ℝ, 0 < α → α < 1 → BoundaryHolder (body s) (ℓ+1) α

theorem Prescribed.to_hypersurface (h : Prescribed k p f s) (hn : 0 < n) (hℓ : 2 ≤ ℓ)
    (hs : ∀ α : ℝ, 0 < α → α < 1 → ∀ x, ‖x‖ = 1 → HolderRegularAt (ℓ+1) α s x) :
    HypersurfaceSolution k p f s ℓ := by
  have hc (x) (hx : ‖x‖ = 1) := (hs (1/2) (by norm_num) (by norm_num) x hx).cont
  have hc' (x) (hx : ‖x‖ = 1) : ContDiffAt ℝ 3 s x :=
    (hc x hx).of_le (by exact_mod_cast (show 3 ≤ ℓ+1 by omega))
  refine ⟨reconstruct hn h hc' (by exact_mod_cast (show ℓ ≠ 0 by omega)) ?_,
    fun α ha ha' => boundary_holder hn h hℓ ha ha'.le (hs α ha ha')⟩
  intro x hx
  simpa using hc _ hx

/-- Passage from existence for the equation of support functions to the
geometric conclusion of Theorem 1.1, for a single surface and all α. -/
theorem geometric_existence (hn : 0 < n) (hℓ : 2 ≤ ℓ)
    (hex : ∃ s, Prescribed k p f s ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ x, ‖x‖ = 1 → HolderRegularAt (ℓ+1) α s x) :
    ∃ s, HypersurfaceSolution k p f s ℓ := by
  obtain ⟨s,h,hs⟩ := hex
  exact ⟨s,h.to_hypersurface hn hℓ hs⟩

/-- Theorem 1.1 for any positive constant datum. -/
theorem theorem_1_1_constant (hk0 : 0 < k) (hk : k < n)
    (_hp : 1 < p) (hpk : p < k + 1) (hℓ : 2 ≤ ℓ) {d : ℝ} (hd : 0 < d) :
    HypersurfaceSolution k p (fun _ : Ambient n => d) (fun _ => roundRadius n k p d) ℓ := by
  apply (round_prescribed hk.le hpk hd).to_hypersurface (hk0.trans hk) hℓ
  exact fun _ _ hα _ _ => HolderRegularAt.of_contDiff hα.le contDiffAt_const

theorem body_constant (n : ℕ) {R : ℝ} (hR : 0 < R) :
    body (fun _ : Ambient n => R) = Metric.closedBall 0 R := by
  ext z
  rw [Metric.mem_closedBall,dist_zero_right]
  constructor
  · intro hz
    by_cases h : z = 0
    · simpa [h] using hR.le
    have hh := hz _ (show ‖‖z‖⁻¹ • z‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) h)
    rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)] at hh
  intro hz x hx
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm z x)
  rw [hx,mul_one] at hh
  exact hh.trans hz

/-- The solution in the constant case is the sphere of radius
(choose(n,k) d)^{1/(k+1-p)}. Only the values of f on the unit sphere matter. -/
theorem round_solution (hk0 : 0 < k) (hk : k < n)
    (_hp : 1 < p) (hpk : p < k + 1) (hℓ : 2 ≤ ℓ) {d : ℝ} (hd : 0 < d)
    (hf : ∀ x, ‖x‖ = 1 → f x = d) :
    ∃ s, Prescribed k p f s ∧ HypersurfaceSolution k p f s ℓ ∧
      frontier (body s) = Metric.sphere 0 (roundRadius n k p d) := by
  let R := roundRadius n k p d
  let u := fun _ : Ambient n => R
  have hR : 0 < R := Real.rpow_pos_of_pos (mul_pos (choose_pos hk.le) hd) _
  have h := round_prescribed hk.le hpk hd
  have hu : Prescribed k p f u := by
    refine ⟨h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [hf _ hx]
    exact h.2.2.2 _ hx
  refine ⟨u,hu,hu.to_hypersurface (hk0.trans hk) hℓ ?_,?_⟩
  · exact fun _ _ hα _ _ => HolderRegularAt.of_contDiff hα.le contDiffAt_const
  · unfold u
    rw [body_constant n hR,frontier_closedBall _ hR.ne']

end PrescribedLp

