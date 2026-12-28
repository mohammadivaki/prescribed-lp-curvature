import PrescribedLp.FourJets
import PrescribedLp.UniformRadial

/-! # The norm and the function represented by a spherical four-jet -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
open PrescribedLp.Uniform

def down4 (n : ℕ) (α : ℝ≥0) : Even4 n α →L[ℝ] Even n α :=
  (ContinuousLinearMap.fst ℝ _ _) ∘L (four n α).subtypeL

def base4 (n : ℕ) (α : ℝ≥0) : Even4 n α →L[ℝ] C2 n α :=
  (even n α).subtypeL ∘L down4 n α

def read4 (n : ℕ) (α : ℝ≥0) : Even4 n α →ₗ[ℝ] (Ambient n → ℝ) :=
  (read n α).comp (down4 n α).toLinearMap

variable (u : Even4 n α)

theorem read4_eq : read4 n α u = lift (base4 n α u) := rfl

theorem third_at (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (read4 n α u))) x = field 3 u.val.2.1 x := by
  have he : fderiv ℝ (fderiv ℝ (read4 n α u)) =ᶠ[𝓝 x] radial 2 (hessian (base4 n α u)) :=
    (eventually_ne_nhds hx).mono fun _ hy => second (base4 n α u) hy
  rw [he.fderiv_eq]
  exact (u.prop x hx).1.fderiv

theorem fourth_at (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (read4 n α u)))) x = field 4 u.val.2.2 x := by
  have he : fderiv ℝ (fderiv ℝ (fderiv ℝ (read4 n α u))) =ᶠ[𝓝 x] field 3 u.val.2.1 :=
    (eventually_ne_nhds hx).mono fun _ hy => third_at u hy
  rw [he.fderiv_eq]
  exact (u.prop x hx).2.fderiv

theorem read4_reg (hx : x ≠ 0) : ContDiffAt ℝ 4 (read4 n α u) x := by
  have h₄ : ContDiffAt ℝ 0 (field 4 u.val.2.2) x :=
    contDiffAt_zero.mpr ⟨{0}ᶜ,eventually_ne_nhds hx,fun _ hy => (field_cont _ _ hy).continuousWithinAt⟩
  have h₃ : ContDiffAt ℝ 1 (field 3 u.val.2.1) x :=
    (contDiffAt_succ_iff_hasFDerivAt (n:=0)).mpr
      ⟨_,⟨{0}ᶜ,eventually_ne_nhds hx,fun y hy => (u.prop y hy).2⟩,h₄⟩
  have h₂ : ContDiffAt ℝ 2 (radial 2 (hessian (base4 n α u))) x :=
    (contDiffAt_succ_iff_hasFDerivAt (n:=1)).mpr
      ⟨_,⟨{0}ᶜ,eventually_ne_nhds hx,fun y hy => (u.prop y hy).1⟩,h₃⟩
  have h₁ : ContDiffAt ℝ 3 (radial 1 (gradient (base4 n α u))) x :=
    (contDiffAt_succ_iff_hasFDerivAt (n:=2)).mpr
      ⟨_,⟨{0}ᶜ,eventually_ne_nhds hx,fun y hy => ((base4 n α u).prop y hy).2⟩,h₂⟩
  exact (contDiffAt_succ_iff_hasFDerivAt (n:=3)).mpr
    ⟨_,⟨{0}ᶜ,eventually_ne_nhds hx,fun y hy => ((base4 n α u).prop y hy).1⟩,h₁⟩

theorem down4_injective : Function.Injective (down4 n α) := by
  intro u v he
  have hv : read4 n α u = read4 n α v := congrArg (read n α) he
  apply Subtype.ext
  refine Prod.ext he (Prod.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_))
  · have hh := third_at u (point_ne p)
    rw [hv,third_at v (point_ne p),field_coe,field_coe] at hh
    exact hh.symm
  · have hh := fourth_at u (point_ne p)
    rw [hv,fourth_at v (point_ne p),field_coe,field_coe] at hh
    exact hh.symm

theorem read4_inj : Function.Injective (restrictSphere (E:=Even4 n α) (n:=n) (read4 n α)) := by
  intro u v he
  apply down4_injective
  apply even_inj
  exact he

theorem base4_norm : ‖base4 n α u‖ ≤ ‖u‖ := by
  change ‖u.val.1‖ ≤ ‖u.val‖
  rw [Prod.norm_def]
  exact le_max_left _ _

theorem third_bound (p : RoundSphere n) : ‖u.val.2.1 p‖ ≤ ‖u‖ := by
  apply (u.val.2.1.norm_coe_le_norm p).trans
  change _ ≤ ‖u.val‖
  rw [Prod.norm_def,Prod.norm_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem fourth_bound (p : RoundSphere n) : ‖u.val.2.2 p‖ ≤ ‖u‖ := by
  apply (u.val.2.2.norm_coe_le_norm p).trans
  change _ ≤ ‖u.val‖
  rw [Prod.norm_def,Prod.norm_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem read4_bound : SphereBound 4 (read4 n α u) ‖u‖ := by
  refine ⟨fun a ha y _ => ?_,fun _ hy => read4_reg u hy,?_⟩
  · rw [pow_zero,one_smul,read4_eq,(lift_ray _).scale a ha]
  intro i hi y hy
  let p : RoundSphere n := ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
  change ‖iteratedFDeriv ℝ i (read4 n α u) p‖ ≤ ‖u‖
  interval_cases i
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact (val_bound (base4 n α u) p).trans (base4_norm u)
  · rw [norm_iteratedFDeriv_one,read4_eq,first_coe]
    exact (grad_bound _ _).trans (base4_norm u)
  · rw [show 2 = 1+1 from rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,read4_eq,
      second_coe]
    exact (hess_bound _ _).trans (base4_norm u)
  · rw [show 3 = 1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one,third_at u (point_ne p),field_coe]
    exact third_bound u p
  · rw [show 4 = 1+1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
      ← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,fourth_at u (point_ne p),field_coe]
    exact fourth_bound u p

end PrescribedLp.Spherical
