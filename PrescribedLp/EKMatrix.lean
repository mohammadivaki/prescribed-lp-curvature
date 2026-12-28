import PrescribedLp.EKInterior
import PrescribedLp.EKFrame

/-! # The matrix of a supporting plane and the inequalities of Evans and Krylov -/

open Filter Topology Finset Matrix
open PaperLib.PDE (mongeAmpereHessian mongeAmpereHessian_apply dotProduct_mongeAmpereHessian_mulVec)
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp.EK

open Trace

variable {n : ℕ} {u : Ambient n → ℝ} {x : Ambient n}
  {e : Fin (n+1) → Ambient n} {w : Fin (n+1) → ℝ} {l L : ℝ}

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def coeff (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n) : Mat n :=
  Matrix.of (fun i j => ∑ r, w r * (e r i * e r j))

theorem coeff_symm (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n) :
    (coeff w e).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, coeff, Matrix.of_apply]
  exact sum_congr rfl fun r _ => by rw [mul_comm (e r j)]

theorem coeff_apply (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n)
    (a b : Ambient n) :
    a.ofLp ⬝ᵥ (coeff w e *ᵥ b.ofLp) = ∑ r, w r * (⟪e r,a⟫ * ⟪e r,b⟫) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec,
    coeff, Matrix.of_apply, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem coeff_lower (he : Orthonormal ℝ e) (hw : ∀ i, l ≤ w i) (a : Ambient n) :
    l * ‖a‖ ^ 2 ≤ (coeff w e).toQuadraticForm' a.ofLp := by
  rw [Matrix.toQuadraticForm'_apply,coeff_apply,← parseval_full he a,mul_sum]
  exact sum_le_sum fun r _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (hw r) (sq_nonneg _)

theorem coeff_upper (he : Orthonormal ℝ e) (hw : ∀ i, |w i| ≤ L) (a b : Ambient n) :
    |a.ofLp ⬝ᵥ (coeff w e *ᵥ b.ofLp)| ≤ L * ‖a‖ * ‖b‖ := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hw 0)
  rw [coeff_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ L * ∑ r, |⟪e r,a⟫| * |⟪e r,b⟫| := by
      rw [mul_sum]
      apply sum_le_sum
      intro r _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hw r) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hL
      have hh := Real.sum_mul_le_sqrt_mul_sqrt univ
        (fun r => |⟪e r,a⟫|) (fun r => |⟪e r,b⟫|)
      simpa only [sq_abs, parseval_full he, Real.sqrt_sq (norm_nonneg _)] using hh

theorem coeff_contract (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n)
    (u : Ambient n → ℝ) (x : Ambient n) :
    ∑ i, ∑ j, coeff w e i j * mongeAmpereHessian u x i j = test w e u x := by
  unfold test quad
  simp_rw [← dotProduct_mongeAmpereHessian_mulVec]
  simp only [coeff, Matrix.of_apply, sum_mul, dotProduct, mulVec, mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem coeff_trace (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n)
    (u : Ambient n → ℝ) (x : Ambient n) :
    (coeff w e * mongeAmpereHessian u x).trace = test w e u x := by
  rw [← coeff_contract,Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [show coeff w e j i = coeff w e i j from congrFun (congrFun (coeff_symm w e).eq i) j]

theorem quad_reg (hu : ContDiffAt ℝ 4 u x) (v : Ambient n) :
    ContDiffAt ℝ 2 (fun y => quad u y v) x :=
  ((((hu.fderiv_right (m := 3) (by norm_num)).fderiv_right (m:=2) (by norm_num)).clm_apply
    contDiffAt_const).clm_apply contDiffAt_const)

theorem quad_dir (hu : ContDiffAt ℝ 2 u x) (v : Ambient n) :
    quad u x v = dir v (dir v u) x := (dir_pair hu v v).symm

theorem quad_comm (hu : ContDiffAt ℝ 4 u x) (v z : Ambient n) :
    quad (fun y => quad u y z) x v = quad (fun y => quad u y v) x z := by
  have he (z : Ambient n) : (fun y => quad u y z) =ᶠ[𝓝 x] dir z (dir z u) :=
    (hu.eventually (by simp)).mono fun _ hy => quad_dir (hy.of_le (by norm_num)) _
  have he' (v z : Ambient n) : dir v (fun y => quad u y z) =ᶠ[𝓝 x] dir v (dir z (dir z u)) :=
    (he z).eventuallyEq_nhds.mono fun _ hy => dir_congr hy v
  rw [quad_dir (quad_reg hu z), quad_dir (quad_reg hu v), dir_congr (he' v z),
    dir_congr (he' z v), dir_four hu]

def line (x v : Ambient n) (t : ℝ) : Ambient n := x + t • v

@[simp] theorem line_zero (x v : Ambient n) : line x v 0 = x := by simp [line]

theorem line_deriv (x v : Ambient n) (t : ℝ) : HasDerivAt (line x v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at h
  exact h

theorem line_reg (hu : ContDiffAt ℝ 2 u x) (v : Ambient n) :
    ContDiffAt ℝ 2 (u ∘ line x v) 0 :=
  (show ContDiffAt ℝ 2 u (line x v 0) by simpa).comp 0
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))

theorem line_second (hu : ContDiffAt ℝ 2 u x) (v : Ambient n) :
    deriv (deriv (u ∘ line x v)) 0 = quad u x v := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 2 u (line x v t) :=
    (line_deriv x v 0).continuousAt.eventually (by simpa using hu.eventually (by simp))
  have he : deriv (u ∘ line x v) =ᶠ[𝓝 0] (dir v u ∘ line x v) :=
    hh.mono fun t ht =>
      ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)).deriv
  have hd : DifferentiableAt ℝ (dir v u) (line x v 0) := by
    rw [line_zero]
    exact (dir_reg hu (a:=1) (by norm_num) v).differentiableAt one_ne_zero
  rw [he.deriv_eq, (hd.hasFDerivAt.comp_hasDerivAt 0 (line_deriv x v 0)).deriv,
    line_zero,quad_dir hu]
  rfl

theorem test_reg (hu : ContDiffAt ℝ 4 u x) (w : Fin (n+1) → ℝ)
    (e : Fin (n+1) → Ambient n) : ContDiffAt ℝ 2 (test w e u) x :=
  ContDiffAt.sum fun i _ => contDiffAt_const.mul (quad_reg hu (e i))

theorem quad_test (hu : ContDiffAt ℝ 4 u x) (w : Fin (n+1) → ℝ)
    (e : Fin (n+1) → Ambient n) (v : Ambient n) :
    quad (test w e u) x v = test w e (fun y => quad u y v) x := by
  let G (i : Fin (n+1)) (t : ℝ) := w i * quad u (line x v t) (e i)
  have hc (i) : ContDiffAt ℝ 2 (G i) 0 :=
    contDiffAt_const.mul (line_reg (quad_reg hu (e i)) v)
  rw [← line_second (test_reg hu w e)]
  change deriv (deriv (fun t => ∑ i, G i t)) 0 = _
  rw [second_sum hc]
  refine sum_congr rfl fun i _ => ?_
  change deriv (deriv (fun t => w i * ((fun y => quad u y (e i)) ∘ line x v) t)) 0 = _
  rw [second_const_mul, line_second (quad_reg hu (e i)), quad_comm hu]
end PrescribedLp.EK
