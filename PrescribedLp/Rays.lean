import PrescribedLp.EKFrame
import PrescribedLp.IsotropicAnnulus
import PrescribedLp.SpectrumTrace

/-! # Estimates for the homogeneous extension on an annulus -/

open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

namespace PrescribedLp.EK
open PrescribedLp.Gradient Isotropic Trace ChouWang
variable {n : ℕ} {s : Ambient n → ℝ} {x : Ambient n} {a M : ℝ}

def Smooth (m : WithTop ℕ∞) (s : Ambient n → ℝ) :=
  ∀ x, ‖x‖ = 1 → ContDiffAt ℝ m s x

theorem Smooth.lower {m l : WithTop ℕ∞} (h : Smooth m s) (hml : l ≤ m) :
    Smooth l s := fun x hx => (h x hx).of_le hml

theorem Smooth.extend_at {m : WithTop ℕ∞} (hs : Smooth m s) (hx : x ≠ 0) :
    ContDiffAt ℝ m (extend s) x := by
  have hn := (contDiffAt_id (𝕜 := ℝ) (n := m)).norm ℝ hx
  have hu : ContDiffAt ℝ m normal x :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact hn.mul ((hs _ (normal_norm hx)).comp x hu)

theorem Smooth.ray_first (hs : Smooth 2 s) (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ (extend s) (a • x) = fderiv ℝ (extend s) x := by
  have hd := ((hs.extend_at (smul_ne_zero ha.ne' hx)).differentiableAt two_ne_zero).hasFDerivAt.comp
    (f := fun z => a • z) x ((hasFDerivAt_id x).const_smul a)
  have he : extend s ∘ (fun z => a • z) =ᶠ[𝓝 x] a • extend s :=
    Eventually.of_forall (extend_homogeneous s a ha)
  have h₁ := ((hs.extend_at hx).differentiableAt two_ne_zero).hasFDerivAt.const_smul a
  have hh := hd.unique (h₁.congr_of_eventuallyEq he)
  ext w
  apply mul_left_cancel₀ ha.ne'
  simpa using DFunLike.congr_fun hh w

theorem Smooth.ray_second (hs : Smooth 2 s) (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ (fderiv ℝ (extend s)) (a • x) = a⁻¹ • fderiv ℝ (fderiv ℝ (extend s)) x := by
  have h₁ := (((hs.extend_at (smul_ne_zero ha.ne' hx)).fderiv_right (m := 1)
    le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun z => a • z) x
      ((hasFDerivAt_id x).const_smul a)
  have h₂ := (((hs.extend_at hx).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt
  have he : fderiv ℝ (extend s) ∘ (fun z => a • z) =ᶠ[𝓝 x] fderiv ℝ (extend s) :=
    (eventually_ne_nhds hx).mono fun _ hz => hs.ray_first hz ha
  have hh := h₁.unique (h₂.congr_of_eventuallyEq he)
  rw [← hh]
  ext v w
  simp [ha.ne']

theorem normal_ne (hx : x ≠ 0) : normal x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [normal_norm hx]; exact one_ne_zero)

theorem Smooth.quad_normal (hs : Smooth 2 s) (hx : x ≠ 0) (v : Ambient n) :
    quad (extend s) x v = ‖x‖⁻¹ * quad (extend s) (normal x) v := by
  have h := hs.ray_second (normal_ne hx) (norm_pos_iff.mpr hx)
  rw [normal_eq hx] at h
  rw [quad,h]
  rfl

theorem Smooth.test_normal (hs : Smooth 2 s) (hx : x ≠ 0)
    (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n) :
    test w e (extend s) x = ‖x‖⁻¹ * test w e (extend s) (normal x) := by
  rw [test,test,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [hs.quad_normal hx,mul_left_comm]

/-- The C² bounds needed on a scalar field on the sphere. -/
theorem radial_two {h : Ambient n → ℝ} (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 2 h x) : ⟪gradient h x,x⟫ = h x := by
  rw [inner_gradient_left]
  have hw : HasFDerivAt h (fderiv ℝ h x) ((1 : ℝ) • x) := by
    simpa using (hh.differentiableAt (by simp)).hasFDerivAt
  have hd := hw.comp_hasDerivAt (f := fun t : ℝ => t • x) 1
    ((hasDerivAt_id' (1 : ℝ)).smul_const x)
  have he : (fun t : ℝ => t * h x) =ᶠ[𝓝 1] h ∘ (fun t : ℝ => t • x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht using (ho t ht x).symm
  simpa using (hd.congr_of_eventuallyEq he).unique ((hasDerivAt_id' (1 : ℝ)).mul_const (h x))

theorem tangent_orth_two {h : Ambient n → ℝ} (ho : ∀ (t : ℝ), 0 < t → ∀ y, h (t • y) = t * h y)
    (hh : ContDiffAt ℝ 2 h x) (hx : ‖x‖ = 1) : ⟪x,tangential h x⟫ = 0 := by
  rw [real_inner_comm,tangential,inner_sub_left,radial_two ho hh,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hx]
  ring

theorem extend_tangential_two (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 2 s x) :
    tangential (extend s) x = sphericalGradient s x := by
  let v := tangential (extend s) x - sphericalGradient s x
  by_contra h
  have hn : v ≠ 0 := sub_ne_zero.mpr h
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hn
  have hs' := extend_regular hx hs
  have ho : ⟪x,w⟫ = 0 := by
    rw [show w = ‖v‖⁻¹ • (tangential (extend s) x - sphericalGradient s x) from rfl,
      real_inner_smul_right,inner_sub_right,tangent_orth_two (extend_homogeneous _) hs' hx,
      sphericalGradient_tangent _ hx,sub_self,mul_zero]
  have h1 := (along_arc (hs'.differentiableAt (by simp)) w).deriv
  rw [extend_arc _ hx hw ho, (along_arc (hs.differentiableAt (by simp)) w).deriv] at h1
  have hz : ⟪v,w⟫ = 0 := by
    rw [show v = tangential (extend s) x - sphericalGradient s x from rfl,
      inner_sub_left,sphericalGradient_pair _ ho,tangential,inner_sub_left,real_inner_smul_left,
      ho,mul_zero,sub_zero,inner_gradient_left,h1,sub_self]
  rw [show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_right] at hz
  exact hn ((inner_self_eq_zero (𝕜 := ℝ)).mp
    ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))))

structure Bounds (s : Ambient n → ℝ) (M : ℝ) : Prop where
  smooth : Smooth 2 s
  val : ∀ x, ‖x‖ = 1 → |s x| ≤ M
  grad : ∀ x, ‖x‖ = 1 → ‖sphericalGradient s x‖ ≤ M
  hess : ∀ x, ‖x‖ = 1 → ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |second s x v| ≤ M

theorem Bounds.grad_le (h : Bounds s M) (hx : x ≠ 0) :
    ‖fderiv ℝ (extend s) x‖ ≤ 2*M := by
  have hi := normal_norm hx
  have hd := h.smooth.lower (l:=2) (by norm_num)
  have he := hd.ray_first (normal_ne hx) (norm_pos_iff.mpr hx)
  rw [normal_eq hx] at he
  have hnorm : ‖gradient (extend s) (normal x)‖ = ‖fderiv ℝ (extend s) (normal x)‖ :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm.norm_map _
  rw [he, ← hnorm]
  have hu := extend_tangential_two hi (h.smooth _ hi)
  rw [tangential,extend_eq _ hi] at hu
  rw [sub_eq_iff_eq_add.mp hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,hi,mul_one,Real.norm_eq_abs,two_mul]
  exact add_le_add (h.grad _ hi) (h.val _ hi)


theorem Smooth.radial_zero_two (hs : Smooth 2 s) (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (extend s)) x x = 0 := by
  let G := fderiv ℝ (extend s)
  have he : G ∘ (fun t : ℝ => t • x) =ᶠ[𝓝 1] fun _ => G x :=
    (lt_mem_nhds (zero_lt_one' ℝ)).mono fun _ ht => hs.ray_first hx ht
  have hd : HasFDerivAt G (fderiv ℝ G x) ((1:ℝ) • x) := by
    rw [one_smul]
    exact (((hs.extend_at hx).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := hd.comp_hasDerivAt 1 ((hasDerivAt_id' (1:ℝ)).smul_const x)
  rw [one_smul] at h₁
  exact h₁.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem Bounds.quad_unit (h : Bounds s M) (hx : ‖x‖ = 1) {u : Ambient n}
    (hu : ‖u‖ = 1) (ho : ⟪x,u⟫ = 0) :
    |quad (extend s) x u| ≤ 2*M := by
  have hs := extend_regular hx (h.smooth _ hx)
  have he := radiiForm_hessian hs u
  have hh := radial_two (extend_homogeneous _) hs
  rw [inner_gradient_left,extend_eq _ hx] at hh
  rw [radiiForm,extend_arc s hx hu ho,Pi.zero_apply,add_zero,hh] at he
  rw [quad,sub_eq_iff_eq_add.mp he.symm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.hess _ hx _ hu ho) (h.val _ hx))

theorem Bounds.quad_le (h : Bounds s M) (hx : ‖x‖ = 1) (v : Ambient n) :
    |quad (extend s) x v| ≤ (2*M) * ‖v‖^2 := by
  have hm := (abs_nonneg _).trans (h.val _ hx)
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  let w := v - ⟪x,v⟫ • x
  have hw : ⟪x,w⟫ = 0 := by simp [w,inner_sub_right,real_inner_smul_right,hx]
  have hw' : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    unfold w
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v x,
      norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg ⟪x,v⟫]
  have he : quad (extend s) x v = quad (extend s) x w := by
    have hz := h.smooth.radial_zero_two hn
    have hz' : fderiv ℝ (fderiv ℝ (extend s)) x v x = 0 := by
      rw [(h.smooth.extend_at hn).isSymmSndFDerivAt (by simp) v x,hz]
      rfl
    simp [quad,w,hz,hz']
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 2*M))
  by_cases hw₀ : w = 0
  · simp [hw₀,quad]
  have hb := h.quad_unit (u:=(‖w‖⁻¹ : ℝ) • w) hx (norm_smul_inv_norm (𝕜:=ℝ) hw₀)
    (by rw [real_inner_smul_right,hw,mul_zero])
  have hw₁ := norm_pos_iff.mpr hw₀
  simp only [quad,map_smul,smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_norm] at hb
  unfold quad
  field_simp at hb
  linarith

end PrescribedLp.EK
