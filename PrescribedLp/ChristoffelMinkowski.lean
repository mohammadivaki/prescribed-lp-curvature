import PrescribedLp.SymmetricMean
import PrescribedLp.CompositionBounds
import PrescribedLp.Remark24

/-! # The even Lp-Christoffel–Minkowski estimate on page 3 -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000
open Metric TauCeti EK Spherical PrescribedLp.Uniform
open scoped NNReal Manifold

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

/-- Replace the curvature polynomial in (1.1) by the reciprocal of the
elementary symmetric polynomial of the radii. -/
def ChristoffelMinkowski (k : ℕ) (p : ℝ) (f s : Ambient n → ℝ) : Prop :=
  Regular s ∧ Positive s ∧ SymmetricData s ∧
    ∀ x, ‖x‖ = 1 → ∃ r : Fin n → ℝ, HasRadii x (radiiForm s s x) r ∧
      (∀ i, 0 < r i) ∧ elem k r = f x * s x ^ (p-1)

def cmRoot (n k : ℕ) (a : ℝ) := (a / (n.choose k : ℝ)) ^ (k : ℝ)⁻¹

theorem ChristoffelMinkowski.to_speed_equation (h : ChristoffelMinkowski k p f s)
    (hk : k ≤ n) (hf : Positive f) :
    SpeedEquation (symmetricMean k) ((p-1)/k) (cmRoot n k ∘ f) s := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x hx
  obtain ⟨r,hr,hr',he⟩ := h.2.2.2 x hx
  refine ⟨r,hr,hr',?_⟩
  rw [symmetricMean,he,mul_comm (f x),mul_div_assoc,Real.mul_rpow
    (Real.rpow_pos_of_pos (h.2.1 x hx) _).le (div_pos (hf _ hx) (choose_pos hk)).le,
    ← Real.rpow_mul (h.2.1 x hx).le,div_eq_mul_inv (p-1)]
  rfl

/-- The C² estimate described immediately before §2. The constant depends
on n, k, p and the lower and C² bounds for the original datum. -/
theorem christoffel_minkowski_estimate (hk₀ : 0 < k) (hk : k ≤ n)
    (hp : 1 < p) (hpk : p < k+1) (hm : 0 < m) :
    ∃ C, 0 < C ∧ ∀ f s : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 2 f →
      (∀ x, m ≤ f x) → SphereNormLE 2 f M → ContMDiff (𝓡 n) 𝓘(ℝ) 4 s →
      ChristoffelMinkowski k p (sphereExtend f) (sphereExtend s) →
      SphereNormLE 2 s C ∧ ∀ x : RoundSphere n, 1/C ≤ s x ∧ s x ≤ C := by
  have hc := choose_pos hk
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : ContDiffAt ℝ (↑(2:ℕ)) (cmRoot n k) y :=
    (contDiffAt_id.div_const _).rpow_const_of_ne (div_pos hy hc).ne'
  obtain ⟨B,hB,hb⟩ := scalar_composition_bound n 2 (K:=Icc m M) (U:=Ioi (0 : ℝ)) isCompact_Icc
    isOpen_Ioi (fun _ hx => hm.trans_le hx.1) hd M
  have hm' : 0 < cmRoot n k m := Real.rpow_pos_of_pos (div_pos hm hc) _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk₀
  obtain ⟨C,hC,hest⟩ := remark_2_4 (hk₀.trans_le hk) (div_pos (sub_pos.mpr hp) hk')
    ((div_lt_one hk').mpr (by linarith)) hm' hB
  refine ⟨C,hC,fun f s hf hl hN hs he => ?_⟩
  let b := cmRoot n k ∘ f
  have ha := hN.datum hl hf
  have hr : sphereExtend b = cmRoot n k ∘ sphereExtend f := by
    funext y
    by_cases hy : y = 0
    · simp [hy,cmRoot,Real.zero_rpow (inv_ne_zero hk'.ne')]
    rw [sphereExtend_of_ne_zero _ hy, Function.comp_apply, sphereExtend_of_ne_zero _ hy]
    rfl
  have hbound := hb _ ha.toSphereBound (fun y hy => ⟨ha.lower_bound y hy,
    (le_abs_self _).trans (ha.toSphereBound.val hy)⟩)
  apply hest _ (SymmetricMean.concave hk₀ hk) b s _ _ _ hs
  · rw [hr]
    exact he.to_speed_equation hk (ha.positive hm)
  · intro y
    apply ContMDiffAt.comp _ _ (hf y)
    exact (hd _ (hm.trans_le (hl y))).contMDiffAt
  · intro y
    exact Real.rpow_le_rpow (div_pos hm hc).le (div_le_div_of_nonneg_right (hl y) hc.le)
      (by positivity)
  · unfold SphereNormLE
    rw [hr]
    exact hbound.bound

end PrescribedLp
