import PrescribedLp.IsotropicAnnulus
import PrescribedLp.MinkowskiComparison
import PrescribedLp.GradientEstimate

/-!
# Uniqueness for the constant datum at the start of the homotopy

The difference of the two Minkowski integrands is a spherical divergence.
The Newton–Maclaurin inequalities and the equation show that this
divergence is nonnegative, with equality only at points where s = 1.
-/

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient Isotropic

variable {n k : ℕ} {q : ℝ} {s : Ambient n → ℝ} {x : Ambient n}

/-- The order-k Minkowski identity in polar coordinates. The radial weight
is fixed independently of the support function. The product of the
principal radii is the area density of the inverse Gauss map. -/
theorem Isotropic.minkowski_integral (hk : k < n)
    (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x)
    (r : Ambient n → Fin n → ℝ)
    (hR : ∀ x, ‖x‖ = 1 → HasRadii x (radiiForm s s x) (r x))
    (hr : ∀ x, ‖x‖ = 1 → ∀ i, 0 < r x i) :
    (∫ y : Ambient n, cutoff ‖y‖ * ‖y‖⁻¹ *
      ((s (normal y) * normCurvature (k+1) (r (normal y)) - normCurvature k (r (normal y))) *
        (∏ i, r (normal y) i))) = 0 := by
  let F := minkowski (extend s) k
  have hc (z : Ambient n) (hz : ‖z‖ = 1) := extend_regular hz (hs z hz)
  have hF (z : Ambient n) (hz : ‖z‖ = 1) : ContDiffAt ℝ 1 F z := minkowski_reg (hc z hz) k
  refine Eq.trans ?_ (integral_tr (liftField_reg hF) (liftField_compact F))
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  by_cases hy : y = 0
  · subst y
    rw [(liftField_near_zero F).fderiv_eq, tr_basis _ (EuclideanSpace.basisFun _ _)]
    simp
  have hn := normal_norm hy
  have hR' : HasRadii (normal y) (radiiForm (extend s) (extend s) (normal y)) (r (normal y)) := by
    apply (hR _ hn).congr
    intro v hv ht
    rw [radiiForm,radiiForm,extend_arc s hn hv ht,extend_eq s hn]
  have ho := extend_homogeneous s
  rw [lift_divergence hy (hF _ hn) (minkowski_tang hn (hc _ hn) ho k)]
  unfold F
  rw [minkowski_divergence hk hn (hc _ hn) ho hR' (hr _ hn), extend_eq s hn]
  rfl

theorem Isotropic.sign_divergence (hs : Auxiliary k q s (fun _ => 1) s)
    (hk0 : k ≠ 0) (hk : k < n) (hq : 1 < q) (hq' : q < 2)
    (hx : ‖x‖ = 1) (hs3 : ContDiffAt ℝ 3 s x) :
    let F := minkowski (extend s) 0 - minkowski (extend s) k
    0 ≤ divS F x ∧ (divS F x = 0 → s x = 1) := by
  obtain ⟨r,hR,hr,he⟩ := hs.2.2 x hx
  have hR' : HasRadii x (radiiForm (extend s) (extend s) x) r := by
    apply hR.congr
    intro v hv ht
    rw [radiiForm,radiiForm,extend_arc s hx hv ht,extend_eq s hx]
  have hs' := extend_regular hx hs3
  have ho := extend_homogeneous s
  have hh := rigidity_integrand hk0 hk hr (hs.2.1 _ hx) hq hq' (by simpa using he)
  have he' : curvature 0 r / (n.choose 0 : ℝ) = 1 := by
    simp [curvature,elem]
  have hd : 0 < ∏ i, r i := Finset.prod_pos fun i _ => hr i
  dsimp only
  obtain ⟨b,_⟩ := principal_frame hx ho hs' hR'
  rw [divS_sub hx b ((minkowski_reg hs' 0).differentiableAt one_ne_zero)
      ((minkowski_reg hs' k).differentiableAt one_ne_zero),
    minkowski_divergence (by omega : 0 < n) hx hs' ho hR' hr,
    minkowski_divergence hk hx hs' ho hR' hr,extend_eq s hx,he', ← sub_mul]
  exact ⟨mul_nonneg hh.1 hd.le,fun h => hh.2 ((mul_eq_zero.mp h).resolve_right hd.ne')⟩

/-- Isotropic rigidity for the fixed point equation, 1 ≤ k < n. -/
theorem Auxiliary.unit_of_smooth (hs : Auxiliary k q s (fun _ => 1) s)
    (hk0 : k ≠ 0) (hk : k < n) (hq : 1 < q) (hq' : q < 2)
    (hs3 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 3 s x) :
    ∀ x, ‖x‖ = 1 → s x = 1 := by
  have h (y : Ambient n) (hy : ‖y‖ = 1) :=
    sign_divergence hs hk0 hk hq hq' hy (hs3 _ hy)
  have hb (y : Ambient n) (hy : ‖y‖ = 1) := extend_regular hy (hs3 y hy)
  intro x hx
  apply (h _ hx).2
  refine divS_zero (fun y hy => (minkowski_reg (hb _ hy) 0).sub
    (minkowski_reg (hb _ hy) k)) ?_ (fun y hy => (h _ hy).1) hx
  intro y hy
  rw [Pi.sub_apply,inner_sub_left,minkowski_tang hy (hb _ hy) (extend_homogeneous _),
    minkowski_tang hy (hb _ hy) (extend_homogeneous _),sub_zero]

end PrescribedLp
