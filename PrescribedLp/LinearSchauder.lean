import PrescribedLp.LinearOperator
import PrescribedLp.RadialHolder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-! # The interior Schauder estimate on spherical caps -/

open Filter Metric Topology Set TauCeti Finset
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical

variable {α : ℝ≥0} {n : ℕ} {T : Lin n α} {a : Coef n α} {c : H n α ℝ}
    {l L : ℝ} {U : Set (Ambient n)}

def radialMatrix (a : Coef n α) (x : Ambient n) : EK.Mat n :=
  Matrix.of (fun i j => radial 0 (a i j) x)

theorem radial_elliptic (ha : PDE.UniformlyEllipticOn univ (matrix a) l L) (hU : U ⊆ outer n) :
    PDE.UniformlyEllipticOn U (radialMatrix a) l L := by
  refine ⟨ha.1,ha.2.1,fun x hx => ?_⟩
  have hn := outer_ne (hU hx)
  have he : radialMatrix a x = matrix a (point x hn) := by
    ext i j
    simp [radialMatrix,matrix,radial_eq _ _ hn]
  rw [he]
  exact ha.2.2 (mem_univ _)

theorem coeff_holder (a : Coef n α) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ {U : Set (Ambient n)}, U ⊆ outer n →
      ∀ i j, HolderOnWith C α (fun x => radialMatrix a x i j) U := by
  let C := ∑ i, ∑ j, 4 * ‖a i j‖₊
  refine ⟨C,fun hU i j => HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  have hC : 4 * ‖a i j‖₊ ≤ C :=
    (single_le_sum (f:=fun r => 4 * ‖a i r‖₊) (by intros; positivity)
      (mem_univ j)).trans (single_le_sum (f:=fun r => ∑ s, 4 * ‖a r s‖₊)
        (by intros; positivity) (mem_univ i))
  exact ((lift_holder hα (a i j) hU).dist_le hx hy).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC) (by positivity))

theorem radial_bound (c : H n α ℝ) {x : Ambient n} (hx : x ∈ outer n) :
    |(-radial 2 c) x| ≤ ((4 * ‖c‖₊ : ℝ≥0) : ℝ) := by
  rw [Pi.neg_apply,abs_neg,radial_eq _ _ (outer_ne hx),smul_eq_mul,abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  push_cast
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (inv_norm_le hx) 2).trans (by norm_num))
    (c.abs_apply_le_norm _) (abs_nonneg _) (by norm_num)

theorem iterated_two_dist (f : Ambient n → ℝ) (x y : Ambient n) :
    dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) =
      dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) y) := by
  simp only [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map]

set_option maxHeartbeats 600000 in
theorem Represents.schauder (h : Represents T a c) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C2 n α, ∀ m : ℝ, 0 ≤ m →
      (∀ p, |value u p| ≤ m) → ∀ p q : RoundSphere n, dist p q ≤ 1/4 →
      dist (hessian u p) (hessian u q) ≤ C * (m + ‖T u‖) * dist p q ^ (α:ℝ) := by
  obtain ⟨l,L,hA⟩ := h.elliptic
  obtain ⟨Ka,ha⟩ := coeff_holder a hα'.le
  let Kc := 32 * ‖c‖₊
  let Mc := 4 * ‖c‖₊
  let r : ℝ := 1/4
  have hr : 0 < r := by norm_num [r]
  let M := (Ka * r ^ (α:ℝ) + Mc * r^2 + Kc * r^(2+(α:ℝ))).toNNReal
  have hm : Ka * r ^ (α:ℝ) + Mc * r^2 + Kc * r^(2+(α:ℝ)) ≤ M := Real.le_coe_toNNReal _
  obtain ⟨C,hC,hS⟩ := PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
    (n:=n) hα hα' l L M
  let d := r ^ (-(2 + (α:ℝ)))
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨C * (d+32),by positivity,?_⟩
  intro u m hm' hu p q hpq
  have hb : ball (q : Ambient n) (2*r) ⊆ outer n := ball_outer q
  have h0 : HolderOnWith 0 α (fun _ : Ambient n => (0:Ambient n)) (ball (q:Ambient n) (2*r)) :=
    HolderOnWith.of_dist_le (by simp)
  have hc : ContDiffOn ℝ 2 (lift u) (ball (q:Ambient n) (2*r)) :=
    fun _ hx => (lift_reg _ (outer_ne (hb hx))).contDiffWithinAt
  have hv : ∀ x ∈ ball (q:Ambient n) (2*r), |lift u x| ≤ (m.toNNReal:ℝ) := by
    intro x hx
    rw [lift_point u (outer_ne (hb hx)),Real.coe_toNNReal m hm']
    exact hu _
  have hM₁ : Ka * r^(α:ℝ) ≤ (M:ℝ) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ Mc * r^2)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hm)
  have hM₂ : Mc * r^2 ≤ (M:ℝ) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ Ka * r^(α:ℝ))).trans
      ((le_add_of_nonneg_right (by positivity)).trans hm)
  have hM₃ : Kc * r^(2+(α:ℝ)) ≤ (M:ℝ) := (le_add_of_nonneg_left (by positivity)).trans hm
  have hR := hS (Mb:=0) (Mu:=m.toNNReal) hr (radial_elliptic hA hb) (ha hb)
    hM₁ h0 (by simp) (by simp) (by simp) (rhs_holder hα'.le c hb).neg
    (fun _ hx => radial_bound _ (hb hx)) hM₂ hM₃ hc hv
    ((rhs_holder hα'.le (T u) hb).neg.congr (fun _ hx => (h.eq_at u (outer_ne (hb hx))).symm))
  have he := hR.dist_le (show (p:Ambient n) ∈ closedBall (q:Ambient n) r from hpq)
    (mem_closedBall_self hr.le)
  rw [iterated_two_dist,second_coe,second_coe] at he
  apply he.trans
  rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal m hm']
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  change C * (d*m + 32*‖T u‖) ≤ _
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hm',mul_nonneg hd (norm_nonneg (T u))]) hC

end PrescribedLp.Spherical
