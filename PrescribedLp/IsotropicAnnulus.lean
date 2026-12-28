import PrescribedLp.IsotropicDivergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Integration of the spherical divergence

Extend the tangent vector field constantly along each ray and multiply
by a radial cutoff supported in the annulus of radii 1/2 and 3/2.
Euclidean integration by parts applies to each coordinate.
-/

open Filter Topology MeasureTheory Finset
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Isotropic

variable {n : ℕ} {x : Ambient n} {F : Ambient n → Ambient n}

def cutoff : ContDiffBump (1 : ℝ) := ⟨1/4,1/2, by norm_num, by norm_num⟩

def normal (x : Ambient n) := ‖x‖⁻¹ • x

theorem normal_norm (hx : x ≠ 0) : ‖normal x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx

theorem normal_eq (hx : x ≠ 0) : ‖x‖ • normal x = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

theorem norm_reg (hx : x ≠ 0) : ContDiffAt ℝ 1 (fun z : Ambient n => ‖z‖) x :=
  (contDiffAt_id (𝕜 := ℝ) (n := 1)).norm ℝ hx

theorem normal_reg (hx : x ≠ 0) : ContDiffAt ℝ 1 normal x :=
  ((norm_reg hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem norm_deriv (hx : x ≠ 0) (v : Ambient n) :
    fderiv ℝ (fun z => ‖z‖) x v = ⟪normal x,v⟫ := by
  have he : (fun z : Ambient n => ‖z‖ * ‖z‖) = fun z => ⟪z,z⟫ := by
    funext z
    rw [real_inner_self_eq_norm_sq,sq]
  have hid : DifferentiableAt ℝ (fun z : Ambient n => z) x := differentiableAt_id
  have hd := (norm_reg hx).differentiableAt one_ne_zero
  have h := congrArg (fun f : Ambient n → ℝ => fderiv ℝ f x v) he
  rw [fderiv_fun_mul hd hd,fderiv_inner_apply ℝ hid hid] at h
  simp [real_inner_comm x v] at h
  rw [normal,real_inner_smul_left,← div_eq_inv_mul,eq_div_iff (norm_ne_zero_iff.mpr hx)]
  linarith only [h]

theorem normal_deriv (hx : x ≠ 0) (v : Ambient n) :
    fderiv ℝ normal x v = ‖x‖⁻¹ • (v - ⟪normal x,v⟫ • normal x) := by
  have he : (fun z : Ambient n => ‖z‖ • normal z) =ᶠ[𝓝 x] id :=
    (eventually_ne_nhds hx).mono fun _ hz => normal_eq hz
  have h := congrArg (fun f : Operator n => f v) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_smul ((norm_reg hx).differentiableAt one_ne_zero)
    ((normal_reg hx).differentiableAt one_ne_zero)] at h
  simp [norm_deriv hx] at h
  rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.mpr hx),eq_sub_iff_add_eq]
  exact h

def liftField (F : Ambient n → Ambient n) (x : Ambient n) :=
  cutoff ‖x‖ • F (normal x)

theorem liftField_near_zero (F : Ambient n → Ambient n) :
    liftField F =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : Ambient n) (by norm_num : (0:ℝ) < 1/2)] with y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  have hc : cutoff.rOut ≤ dist ‖y‖ 1 := by
    rw [Real.dist_eq]
    change 1/2 ≤ _
    exact (by linarith : 1/2 ≤ -(‖y‖-1)).trans (neg_le_abs _)
  rw [liftField,cutoff.zero_of_le_dist hc,zero_smul]

theorem liftField_compact (F : Ambient n → Ambient n) : HasCompactSupport (liftField F) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ambient n) 2)
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  have hc : cutoff.rOut ≤ dist ‖y‖ 1 := by
    rw [Real.dist_eq]
    change 1/2 ≤ _
    exact (by linarith : 1/2 ≤ ‖y‖-1).trans (le_abs_self _)
  rw [liftField,cutoff.zero_of_le_dist hc,zero_smul]

theorem cutoff_reg : ContDiff ℝ 1 (fun t => cutoff t) :=
  cutoff.contDiff (n:=1)

theorem liftField_reg (hF : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 1 F y) :
    ContDiff ℝ 1 (liftField F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    exact contDiffAt_const.congr_of_eventuallyEq (liftField_near_zero F)
  · exact (cutoff_reg.contDiffAt.comp y (norm_reg hy)).smul
      ((hF _ (normal_norm hy)).comp y (normal_reg hy))

theorem liftField_deriv (hx : x ≠ 0) (hF : ContDiffAt ℝ 1 F (normal x)) (v : Ambient n) :
    fderiv ℝ (liftField F) x v =
      (cutoff ‖x‖ * ‖x‖⁻¹) • (fderiv ℝ F (normal x) (v - ⟪normal x,v⟫ • normal x)) +
      (fderiv ℝ cutoff ‖x‖ ⟪normal x,v⟫) • F (normal x) := by
  have h1 := (norm_reg hx).differentiableAt one_ne_zero
  have h2 := (normal_reg hx).differentiableAt one_ne_zero
  have h3 := hF.differentiableAt one_ne_zero
  have h4 := cutoff_reg.differentiable one_ne_zero ‖x‖
  change fderiv ℝ (fun y => (cutoff ∘ (fun z => ‖z‖)) y • (F ∘ normal) y) x v = _
  rw [fderiv_fun_smul (h4.comp x h1) (h3.comp x h2),
    fderiv_comp _ h4 h1, fderiv_comp _ h3 h2]
  simp [norm_deriv hx, normal_deriv hx, mul_smul]

theorem lift_divergence (hx : x ≠ 0) (hF : ContDiffAt ℝ 1 F (normal x))
    (ht : ⟪F (normal x),normal x⟫ = 0) :
    tr (fderiv ℝ (liftField F) x) = cutoff ‖x‖ * ‖x‖⁻¹ * divS F (normal x) := by
  let y := normal x
  have hy : ‖y‖ = 1 := normal_norm hx
  let e : OrthonormalBasis (Fin n) ℝ (tang y) :=
    (stdOrthonormalBasis ℝ (tang y)).reindex (finCongr (tang_dim hy))
  rw [tr_split hy e, divS_split hy e]
  have hz : ⟪fderiv ℝ (liftField F) x y,y⟫ = 0 := by
    have hh : ⟪normal x,y⟫ = 1 := by
      change ⟪y,y⟫ = _
      rw [real_inner_self_eq_norm_sq,hy,one_pow]
    rw [liftField_deriv hx hF, hh, one_smul, show y - normal x = 0 from sub_self _,
      map_zero,smul_zero,zero_add,real_inner_smul_left,show ⟪F (normal x),y⟫ = 0 from ht,
      mul_zero]
  rw [hz, zero_add,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : ⟪normal x,(e i : Ambient n)⟫ = 0 := mem_tang.mp (e i).prop
  rw [liftField_deriv hx hF,hi,zero_smul,sub_zero,map_zero,zero_smul,add_zero,
    real_inner_smul_left]

theorem tr_continuous (hF : ContDiff ℝ 1 F) :
    Continuous (fun x => tr (fderiv ℝ F x)) := by
  have hd := hF.continuous_fderiv (by simp)
  simp_rw [tr_basis _ (EuclideanSpace.basisFun _ _)]
  exact continuous_finsetSum _ fun i _ =>
    (hd.clm_apply continuous_const).inner continuous_const

theorem tr_compact (hF : HasCompactSupport F) :
    HasCompactSupport (fun x => tr (fderiv ℝ F x)) := by
  apply (hF.fderiv ℝ).comp_left (g := tr)
  rw [tr_basis _ (EuclideanSpace.basisFun _ _)]
  simp

theorem integral_directional {g : Ambient n → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : Ambient n) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have hc : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (hgc.fderiv ℝ).comp_left (g := fun h : Ambient n →L[ℝ] ℝ => h v) rfl
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hd
  have hi' := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hgc
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := v) (f := fun _ => (1:ℝ)) (g := g)
    (by simp) (by simpa) (by simpa) (fun _ _ => differentiableAt_const _)
    (fun z _ => hg.differentiable one_ne_zero z)
  simpa using hh

theorem integral_tr (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, tr (fderiv ℝ F x) = 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have h (i : Fin (n+1)) : (fun x => ⟪fderiv ℝ F x (e i), e i⟫) =
      fun x => fderiv ℝ (fun y => ⟪F y,e i⟫) x (e i) := by
    funext x
    rw [fderiv_inner_apply ℝ (hF.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp
  simp_rw [tr_basis _ e]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro i _
    rw [h i]
    exact integral_directional (hF.inner ℝ contDiff_const)
      (hFc.comp_left (g := fun v => ⟪v,e i⟫) (inner_zero_left _)) _
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const
    · exact (hFc.fderiv ℝ).comp_left (g := fun P : Operator n => ⟪P (e i),e i⟫) (inner_zero_left _)

/-- A nonnegative spherical divergence vanishes identically. -/
theorem divS_zero (hF : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 1 F y)
    (ht : ∀ y, ‖y‖ = 1 → ⟪F y,y⟫ = 0)
    (hn : ∀ y, ‖y‖ = 1 → 0 ≤ divS F y) (hx : ‖x‖ = 1) : divS F x = 0 := by
  let g (y : Ambient n) := tr (fderiv ℝ (liftField F) y)
  have hg : 0 ≤ g := by
    intro y
    change 0 ≤ tr (fderiv ℝ (liftField F) y)
    by_cases hy : y = 0
    · subst y
      rw [(liftField_near_zero F).fderiv_eq, tr_basis _ (EuclideanSpace.basisFun _ _)]
      simp
    rw [lift_divergence hy (hF _ (normal_norm hy)) (ht _ (normal_norm hy))]
    exact mul_nonneg (mul_nonneg cutoff.nonneg (by positivity)) (hn _ (normal_norm hy))
  have hc : Continuous g := tr_continuous (liftField_reg hF)
  have hint := hc.integrable_of_hasCompactSupport (μ := volume) (tr_compact (liftField_compact F))
  have he : g = 0 := (hc.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hg hint).mp
      (integral_tr (liftField_reg hF) (liftField_compact F)))
  have h := congrFun he x
  have hx' : x ≠ 0 := by intro hz; simp [hz] at hx
  unfold g at h
  rw [lift_divergence hx' (hF _ (normal_norm hx')) (ht _ (normal_norm hx'))] at h
  have hh : cutoff 1 = 1 := cutoff.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, dist_self]; exact cutoff.rIn_pos.le)
  simpa [normal,hx,hh] using h

end PrescribedLp.Isotropic
