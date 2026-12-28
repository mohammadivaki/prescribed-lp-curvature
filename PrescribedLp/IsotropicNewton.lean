import PrescribedLp.IsotropicWeights

/-! # The Newton transformations of the Hessian of the support function -/

open Finset Module Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Isotropic
open PrescribedLp.Gradient

variable {n : ℕ} {x : Ambient n} {s : Ambient n → ℝ}
    {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang x)}

abbrev Operator (n : ℕ) := Ambient n →L[ℝ] Ambient n

def tr (B : Operator n) := LinearMap.trace ℝ (Ambient n) B.toLinearMap

theorem tr_basis (B : Operator n) (u : OrthonormalBasis (Fin (n+1)) ℝ (Ambient n)) :
    tr B = ∑ i, ⟪B (u i),u i⟫ := by
  rw [tr, LinearMap.trace_eq_matrix_trace ℝ u.toBasis, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, real_inner_comm]
  change u.toBasis.equivFun _ i = _
  rw [OrthonormalBasis.coe_toBasis_repr, OrthonormalBasis.coe_toBasis]
  exact u.repr_apply_apply _ _

theorem tr_split (hx : ‖x‖ = 1) (e : OrthonormalBasis (Fin n) ℝ (tang x)) (B : Operator n) :
    tr B = ⟪B x,x⟫ + ∑ i, ⟪B (e i),(e i : Ambient n)⟫ := by
  let d : Fin (n+1) → Ambient n := Fin.cons x (fun i => (e i : Ambient n))
  have hd : Orthonormal ℝ d := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [d, hx]
    · simp [d, Ne.symm (Fin.succ_ne_zero b), mem_tang.mp (e b).prop]
    · simp [d, real_inner_comm x (e a : Ambient n), mem_tang.mp (e a).prop]
    · simp only [d, Fin.cons_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp e.orthonormal a b
  have he := hd.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Ambient])
  rw [tr_basis B (OrthonormalBasis.mk hd he.ge), Fin.sum_univ_succ]
  simp only [OrthonormalBasis.coe_mk,d, Fin.cons_zero, Fin.cons_succ]

theorem tr_reg {P : Ambient n → Operator n} (hp : ContDiffAt ℝ 1 P x) :
    ContDiffAt ℝ 1 (fun y => tr (P y)) x := by
  simp_rw [tr_basis _ (EuclideanSpace.basisFun _ _)]
  exact ContDiffAt.sum fun _ _ => (hp.clm_apply contDiffAt_const).inner ℝ contDiffAt_const

def scalar (P B : Operator n) (j : ℕ) := tr (P.comp B) / (j + 1 : ℝ)

/-- The j-th Newton transformation, with T₀ the identity. -/
def newton (s : Ambient n → ℝ) : ℕ → Ambient n → Operator n
  | 0, _ => ContinuousLinearMap.id ℝ _
  | j+1, y =>
      scalar (newton s j y) (radii s y) j • ContinuousLinearMap.id ℝ _ -
        (newton s j y).comp (radii s y)

theorem newton_reg (hs : ContDiffAt ℝ 3 s x) (j : ℕ) :
    ContDiffAt ℝ 1 (newton s j) x := by
  induction j with
  | zero => exact contDiffAt_const
  | succ j ih =>
    have hh : ContDiffAt ℝ 1 (radii s) x :=
      (grad_reg hs).fderiv_right (by norm_num)
    have h := ih.clm_comp hh
    exact (((tr_reg h).div_const _).smul contDiffAt_const).sub h

theorem tr_deriv {P : Ambient n → Operator n} (hp : DifferentiableAt ℝ P x) (v : Ambient n) :
    fderiv ℝ (fun y => tr (P y)) x v = tr (fderiv ℝ P x v) := by
  let d := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  simp_rw [tr_basis _ d]
  rw [fderiv_fun_sum (A := fun i y => ⟪P y (d i),d i⟫)
    (fun i _ => (hp.clm_apply (differentiableAt_const (d i))).inner ℝ
      (differentiableAt_const (d i))), clm_sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [fderiv_inner_apply ℝ (hp.clm_apply (differentiableAt_const _))
      (differentiableAt_const _), fderiv_clm_apply hp (differentiableAt_const _)]
  simp

def sigma (s : Ambient n → ℝ) (j : ℕ) (y : Ambient n) :=
  scalar (newton s j y) (radii s y) j

theorem sigma_reg (hs : ContDiffAt ℝ 3 s x) (j : ℕ) :
    ContDiffAt ℝ 1 (sigma s j) x := by
  have hh : ContDiffAt ℝ 1 (radii s) x := (grad_reg hs).fderiv_right (by norm_num)
  exact (tr_reg ((newton_reg hs j).clm_comp hh)).div_const _

theorem newton_deriv (hs : ContDiffAt ℝ 3 s x) (j : ℕ) (u v : Ambient n) :
    fderiv ℝ (newton s (j+1)) x v u =
      fderiv ℝ (sigma s j) x v • u - (newton s j x (fderiv ℝ (radii s) x v u) +
        fderiv ℝ (newton s j) x v (radii s x u)) := by
  have hd := (newton_reg hs j).differentiableAt one_ne_zero
  have hf := (sigma_reg hs j).differentiableAt one_ne_zero
  have hI := differentiableAt_const (𝕜 := ℝ) (x := x) (ContinuousLinearMap.id ℝ (Ambient n))
  change fderiv ℝ (fun y => sigma s j y • ContinuousLinearMap.id ℝ (Ambient n) -
    (newton s j y).comp (radii s y)) x v u = _
  rw [fderiv_fun_sub (hf.fun_smul hI) (hd.clm_comp (dradii_reg hs)),
    fderiv_fun_smul hf hI, fderiv_clm_comp hd (dradii_reg hs)]
  simp

theorem sigma_deriv (hs : ContDiffAt ℝ 3 s x) (j : ℕ) (v : Ambient n) :
    fderiv ℝ (sigma s j) x v =
      tr ((newton s j x).comp (fderiv ℝ (radii s) x v) +
        (fderiv ℝ (newton s j) x v).comp (radii s x)) / (j+1 : ℝ) := by
  have hd := (newton_reg hs j).differentiableAt one_ne_zero
  have hh : ContDiffAt ℝ 1 (radii s) x := (grad_reg hs).fderiv_right (by norm_num)
  have hc := (tr_reg ((newton_reg hs j).clm_comp hh)).differentiableAt one_ne_zero
  unfold sigma scalar
  simp_rw [div_eq_mul_inv]
  rw [fderiv_fun_mul hc (differentiableAt_const _)]
  simp [tr_deriv (hd.clm_comp (dradii_reg hs)), fderiv_clm_comp hd (dradii_reg hs), mul_comm]

theorem newton_radial (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (j : ℕ) {u : Ambient n} (hu : ⟪u,x⟫ = 0) : ⟪newton s j x u,x⟫ = 0 := by
  induction j generalizing u with
  | zero => exact hu
  | succ j ih =>
    change ⟪sigma s j x • u - newton s j x (radii s x u), x⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, hu, ih (radial_pair ho hs _), mul_zero, sub_zero]

theorem diagonalize (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (j : ℕ) :
    ∀ i, ∀ v, ⟪newton s j x v,(e i : Ambient n)⟫ =
      weight j r i * ⟪v,(e i : Ambient n)⟫ := by
  induction j with
  | zero => intro i v; rw [weight_zero, one_mul]; rfl
  | succ j ih =>
    have hσ : sigma s j x = elem (j+1) r := by
      rw [sigma, scalar, tr_split hx e]
      simp only [ContinuousLinearMap.comp_apply, radial_zero ho hs, map_zero,
        inner_zero_left, zero_add]
      rw [div_eq_iff (by positivity), mul_comm, ← weight_euler]
      refine sum_congr rfl fun i _ => ?_
      rw [ih, he, real_inner_smul_left, real_inner_self_eq_norm_sq,
        Submodule.norm_coe,e.norm_eq_one,one_pow,mul_one]
    intro i v
    change ⟪sigma s j x • v - newton s j x (radii s x v), (e i : Ambient n)⟫ = _
    rw [inner_sub_left,real_inner_smul_left,hσ,ih,hessian_symm hs,he,
      real_inner_smul_left,real_inner_comm v (e i : Ambient n),weight_succ]
    ring

theorem scalar_diag (hs : ContDiffAt ℝ 3 s x) (u v : Ambient n) :
    fderiv ℝ (fun y => ⟪radii s y u,u⟫) x v =
      ⟪fderiv ℝ (radii s) x v u,u⟫ := by
  rw [fderiv_inner_apply ℝ ((dradii_reg hs).clm_apply (differentiableAt_const u))
      (differentiableAt_const u), fderiv_clm_apply (dradii_reg hs) (differentiableAt_const u)]
  simp

theorem scalar_diag_radial (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y) (v : Ambient n) :
    ⟪fderiv ℝ (radii s) x v x,x⟫ = 0 := by
  have he : (fun y => ⟪radii s y x,y⟫) =ᶠ[𝓝 x] fun _ => 0 :=
    (hs.eventually (by simp)).mono fun _ hy => radial_pair ho hy x
  have hd := congrArg (fun u : Ambient n →L[ℝ] ℝ => u v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_inner_apply ℝ ((dradii_reg hs).clm_apply (differentiableAt_const x))
      (show DifferentiableAt ℝ (fun y : Ambient n => y) x from differentiableAt_id),
    fderiv_clm_apply (dradii_reg hs) (differentiableAt_const x), radial_zero ho hs] at hd
  simpa using hd

theorem differentiable_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} {a : Fin n → E → ℝ} (ha : ∀ i, DifferentiableAt ℝ (a i) y)
    (j : ℕ) (i : Fin n) : DifferentiableAt ℝ (fun z => weight j (fun l => a l z) i) y := by
  unfold weight
  exact DifferentiableAt.fun_sum fun I _ =>
    (HasFDerivAt.finsetProd (g := a) fun i _ => (ha i).hasFDerivAt).differentiableAt

def diag (s : Ambient n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (i : Fin n) (y : Ambient n) := ⟪radii s y (e i),(e i : Ambient n)⟫

def w (s : Ambient n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (j : ℕ) (i : Fin n) (y : Ambient n) := weight j (fun a => diag s e a y) i

theorem diag_diff (hs : ContDiffAt ℝ 3 s x) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (i : Fin n) : DifferentiableAt ℝ (diag s e i) x :=
  ((dradii_reg hs).clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)

theorem diag_at (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) :
    (fun i => diag s e i x) = r := by
  funext i
  rw [diag,he, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Submodule.norm_coe,e.norm_eq_one,one_pow,mul_one]

theorem sigma_step (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (j : ℕ) (v : Ambient n)
    (ih : ∀ i, ⟪fderiv ℝ (newton s j) x v (e i),(e i : Ambient n)⟫ =
      fderiv ℝ (w s e j i) x v) :
    fderiv ℝ (sigma s j) x v =
      fderiv ℝ (fun y => elem (j+1) (fun i => diag s e i y)) x v := by
  have hd := diag_diff hs e
  have hw (i : Fin n) : DifferentiableAt ℝ (w s e j i) x := differentiable_weight hd j i
  have hsum : (fun y => ∑ i, w s e j i y * diag s e i y) = fun y =>
      (j+1 : ℝ) * elem (j+1) (fun i => diag s e i y) :=
    funext fun y => weight_euler j (fun i => diag s e i y)
  rw [sigma_deriv hs, tr_split hx e]
  have hadd (B C : Operator n) (u : Ambient n) : (B+C) u = B u + C u := rfl
  simp only [hadd, ContinuousLinearMap.comp_apply, radial_zero ho hs,
    map_zero,add_zero,newton_radial hs ho j (scalar_diag_radial hs ho v),zero_add]
  rw [div_eq_iff (by positivity), mul_comm]
  have h := congrArg (fun f : Ambient n → ℝ => fderiv ℝ f x v) hsum
  rw [fderiv_fun_sum (A := fun i y => w s e j i y * diag s e i y)
      (fun i _ => (hw i).fun_mul (hd i)), clm_sum_apply,
      fderiv_fun_mul (differentiableAt_const _) (differentiable_elem hd _)] at h
  simp at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (hw i) (hd i), inner_add_left, diagonalize hx hs ho he,
    he, map_smul,real_inner_smul_left,ih]
  have hh : w s e j i x = weight j r i := by rw [w,diag_at he]
  have h1 := congrFun (diag_at he) i
  change diag s e i x = r i at h1
  change _ = w s e j i x * fderiv ℝ (diag s e i) x v +
      diag s e i x * fderiv ℝ (w s e j i) x v
  rw [hh,h1]
  unfold diag
  rw [scalar_diag hs]

theorem newton_diag_deriv (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (j : ℕ) (v : Ambient n) :
    ∀ i, ⟪fderiv ℝ (newton s j) x v (e i),(e i : Ambient n)⟫ =
      fderiv ℝ (w s e j i) x v := by
  induction j with
  | zero =>
    intro i
    have hw : w s e 0 i = fun _ => 1 := funext fun _ => weight_zero _ _
    have ht : newton s 0 = fun _ => ContinuousLinearMap.id ℝ _ := rfl
    simp [hw,ht]
  | succ j ih =>
    intro i
    have hd := diag_diff hs e
    have hh : DifferentiableAt ℝ (w s e j i) x := differentiable_weight hd j i
    have hw : w s e (j+1) i = fun y =>
        elem (j+1) (fun l => diag s e l y) - w s e j i y * diag s e i y :=
      funext fun y => weight_succ j _ i
    rw [newton_deriv hs,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      Submodule.norm_coe,e.norm_eq_one,one_pow,mul_one,inner_add_left,
      diagonalize hx hs ho he,he,map_smul,real_inner_smul_left,ih,
      sigma_step hx hs ho he j v ih,hw,fderiv_fun_sub (differentiable_elem hd _)
        (hh.fun_mul (hd i)),fderiv_fun_mul hh (hd i)]
    have h1 := congrFun (diag_at he) i
    change diag s e i x = r i at h1
    have h2 : w s e j i x = weight j r i := by rw [w,diag_at he]
    simp [h1,h2]
    unfold diag
    rw [scalar_diag hs]
    exact Or.inl rfl

/-- First variation of the elementary symmetric polynomial of the Hessian. -/
theorem sigma_variation (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (j : ℕ) (v : Ambient n) :
    fderiv ℝ (sigma s j) x v = ∑ i, weight j r i *
      ⟪fderiv ℝ (radii s) x v (e i),(e i : Ambient n)⟫ := by
  rw [sigma_step hx hs ho he j v (newton_diag_deriv hx hs ho he j v),
    derivative_elem (diag_diff hs e),diag_at he]
  exact sum_congr rfl fun i _ => congrArg (weight j r i * ·) (scalar_diag hs _ _)

theorem expand_tangent {v : Ambient n} (hv : v ∈ tang x)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    ∑ i, ⟪v,(e i : Ambient n)⟫ • (e i : Ambient n) = v := by
  have he := congrArg Subtype.val (e.sum_repr ⟨v,hv⟩)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,
    OrthonormalBasis.repr_apply_apply,Submodule.coe_inner,real_inner_comm v] at he
  exact he

/-- The Newton transformations are divergence free. -/
theorem div_newton (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) (j : ℕ)
    (v : Ambient n) (hv : v ∈ tang x) :
    ∑ i, ⟪fderiv ℝ (newton s j) x (e i) v,(e i : Ambient n)⟫ = 0 := by
  induction j generalizing v with
  | zero =>
    have ht : newton s 0 = fun _ => ContinuousLinearMap.id ℝ _ := rfl
    simp [ht]
  | succ j ih =>
    have h1 : ∑ i, fderiv ℝ (sigma s j) x (e i) * ⟪v,(e i : Ambient n)⟫ =
        fderiv ℝ (sigma s j) x v := by
      have hh := congrArg (fderiv ℝ (sigma s j) x) (expand_tangent hv e)
      rw [map_sum] at hh
      simp only [map_smul, smul_eq_mul] at hh
      exact (sum_congr rfl fun _ _ => mul_comm _ _).trans hh
    have hc (i : Fin n) : fderiv ℝ (radii s) x (e i) v =
        fderiv ℝ (radii s) x v (e i) :=
      ((grad_reg hs).isSymmSndFDerivAt (by simp)).eq _ _
    simp_rw [newton_deriv hs,inner_sub_left,inner_add_left,real_inner_smul_left,
      diagonalize hx hs ho he,hc]
    rw [sum_sub_distrib,sum_add_distrib,h1,ih _ (radii_on_tangent ho hs _), add_zero,
      sigma_variation hx hs ho he,sub_self]

end PrescribedLp.Isotropic
