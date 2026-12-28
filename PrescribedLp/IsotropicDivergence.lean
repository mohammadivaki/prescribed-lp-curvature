import PrescribedLp.IsotropicNewton

/-! # The Minkowski integrands as spherical divergences -/

open Finset Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Isotropic
open PrescribedLp.Gradient

variable {n : ℕ} {x : Ambient n} {s : Ambient n → ℝ}
    {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang x)}

def divS (F : Ambient n → Ambient n) (x : Ambient n) :=
  tr (fderiv ℝ F x) - ⟪fderiv ℝ F x x,x⟫

theorem divS_split (hx : ‖x‖ = 1) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (F : Ambient n → Ambient n) :
    divS F x = ∑ i, ⟪fderiv ℝ F x (e i),(e i : Ambient n)⟫ := by
  rw [divS,tr_split hx e,add_sub_cancel_left]

def field (s : Ambient n → ℝ) (j : ℕ) (x : Ambient n) :=
  newton s j x (tangential s x)

theorem field_tang (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y) (j : ℕ) :
    ⟪field s j x,x⟫ = 0 := by
  apply newton_radial hs ho
  rw [real_inner_comm,tangent_orth ho hs hx]

theorem tangential_reg (hs : ContDiffAt ℝ 3 s x) : ContDiffAt ℝ 1 (tangential s) x :=
  ((grad_reg hs).of_le (by norm_num)).sub ((hs.of_le (by norm_num)).smul contDiffAt_id)

theorem field_reg (hs : ContDiffAt ℝ 3 s x) (j : ℕ) :
    ContDiffAt ℝ 1 (field s j) x := (newton_reg hs j).clm_apply (tangential_reg hs)

theorem tangential_component (hs : ContDiffAt ℝ 3 s x)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (i : Fin n) :
    ⟪fderiv ℝ (tangential s) x (e i),(e i : Ambient n)⟫ = r i - s x := by
  have hid : DifferentiableAt ℝ (fun y : Ambient n => y) x := differentiableAt_id
  have hd := hs.differentiableAt (by simp)
  unfold tangential
  rw [fderiv_fun_sub ((grad_reg hs).differentiableAt (by simp)) (hd.fun_smul hid),
    fderiv_fun_smul hd hid]
  simp [← show radii s = fderiv ℝ (gradient s) by rfl, he, inner_sub_left,
    inner_add_left,real_inner_smul_left, Submodule.norm_coe,
    mem_tang.mp (e i).prop,e.norm_eq_one]

theorem divS_field (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (j : ℕ) (hj : j ≤ n) :
    divS (field s j) x = (j+1 : ℝ) * elem (j+1) r - ((n:ℝ)-j) * elem j r * s x := by
  rw [divS_split hx e]
  unfold field
  rw [fderiv_clm_apply ((newton_reg hs j).differentiableAt one_ne_zero)
    ((tangential_reg hs).differentiableAt one_ne_zero)]
  have h (i : Fin n) :
      ⟪newton s j x (fderiv ℝ (tangential s) x (e i)) +
        fderiv ℝ (newton s j) x (e i) (tangential s x),(e i : Ambient n)⟫ =
        weight j r i * r i - weight j r i * s x +
        ⟪fderiv ℝ (newton s j) x (e i) (tangential s x),(e i : Ambient n)⟫ := by
    rw [inner_add_left, diagonalize hx hs ho he, tangential_component hs he, mul_sub]
  simp [h, sum_add_distrib, sum_sub_distrib,
    div_newton hx hs ho he j _ (mem_tang.mpr (tangent_orth ho hs hx)),
    weight_euler, ← sum_mul, weight_sum j hj]

theorem divS_smul {F : Ambient n → Ambient n} (hx : ‖x‖ = 1)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) (hf : DifferentiableAt ℝ F x) (c : ℝ) :
    divS (c • F) x = c * divS F x := by
  rw [divS_split hx e, divS_split hx e, fderiv_const_smul hf, mul_sum]
  exact sum_congr rfl fun _ _ => real_inner_smul_left _ _ _

theorem divS_sub {F G : Ambient n → Ambient n} (hx : ‖x‖ = 1)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) :
    divS (F-G) x = divS F x - divS G x := by
  rw [divS_split hx e, divS_split hx e, divS_split hx e, fderiv_sub hf hg,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => inner_sub_left _ _ _

def factor (n k : ℕ) := -((n.choose k : ℝ) * (n-k : ℕ))⁻¹

/-- The order-k Minkowski vector field in Gauss map coordinates. -/
def minkowski (s : Ambient n → ℝ) (k : ℕ) :=
  factor n (n-(k+1)) • field s (n-(k+1))

theorem minkowski_reg (hs : ContDiffAt ℝ 3 s x) (k : ℕ) :
    ContDiffAt ℝ 1 (minkowski s k) x :=
  contDiffAt_const.smul (field_reg hs _)

theorem minkowski_tang (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y) (k : ℕ) :
    ⟪minkowski s k x,x⟫ = 0 := by
  rw [minkowski,Pi.smul_apply,real_inner_smul_left,field_tang hx hs ho,mul_zero]

theorem scale_divergence {j : ℕ} (hj : j < n) (r : Fin n → ℝ) (a : ℝ) :
    factor n j * ((j+1 : ℝ) * elem (j+1) r - ((n:ℝ)-j) * elem j r * a) =
      a * (elem j r / (n.choose j : ℝ)) - elem (j+1) r / (n.choose (j+1) : ℝ) := by
  have hh : (n.choose (j+1) : ℝ) * (j+1 : ℝ) = (n.choose j : ℝ) * (n-j : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have h1 := choose_pos hj
  have h0 := choose_pos hj.le
  have h2 : (0:ℝ) < ↑(n - j) := by exact_mod_cast Nat.sub_pos_of_lt hj
  rw [factor, ← Nat.cast_sub hj.le]
  field_simp
  linarith only [congrArg (fun z => z * elem (j+1) r) hh]

theorem curvature_weighted {j : ℕ} (hj : j ≤ n) (hr : ∀ i, 0 < r i) :
    curvature j r / (n.choose j : ℝ) * (∏ i, r i) = elem (n-j) r / (n.choose (n-j) : ℝ) := by
  have hp := elem_pos (k:=n) le_rfl hr
  rw [curvature_quotient hj hr, ← elem_top, Nat.choose_symm hj]
  field_simp

theorem minkowski_divergence {k : ℕ} (hk : k < n)
    (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hR : HasRadii x (radiiForm s s x) r) (hr : ∀ i, 0 < r i) :
    divS (minkowski s k) x =
      (s x * (curvature (k+1) r / (n.choose (k+1) : ℝ)) -
        curvature k r / (n.choose k : ℝ)) * (∏ i, r i) := by
  obtain ⟨b,hb⟩ := principal_frame hx ho hs hR
  have hj : n-(k+1) < n := by omega
  rw [minkowski,divS_smul hx b ((field_reg hs _).differentiableAt one_ne_zero),
    divS_field hx hs ho hb _ hj.le,scale_divergence hj,sub_mul,mul_assoc,
    curvature_weighted hk hr, curvature_weighted hk.le hr,show n - (k+1) + 1 = n-k by omega]

end PrescribedLp.Isotropic
