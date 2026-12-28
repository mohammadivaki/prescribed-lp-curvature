import PrescribedLp.Orbit
import PrescribedLp.Rotation
import PrescribedLp.JetBound

/-! # Recovering the Hessian from the rotated solutions -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {a : Pair n α} {q : ℝ} {u w : C2 n α} {v g : Ambient n → ℝ}


def transform (R : Endom n) (Q : Hess n) : Hess n :=
  ((ContinuousLinearMap.compL ℝ (Ambient n) (Ambient n) ℝ).flip R) ∘L Q ∘L R

@[simp] theorem transform_apply (R : Endom n) (Q : Hess n) (v w : Ambient n) :
    transform R Q v w = Q (R v) (R w) := rfl

theorem transform_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun z : Endom n × Hess n => transform z.1 z.2) :=
  (((ContinuousLinearMap.compL ℝ (Ambient n) (Ambient n) ℝ).flip.contDiff.comp
    contDiff_fst).clm_comp contDiff_snd).clm_comp contDiff_fst

theorem lifted_equality (hu : Auxiliary k q v g (lift u)) (hv : Positive v) (hg : Positive g)
    (hk : k ≤ n) (hq : 0 < q) (A : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (hw : Auxiliary k q (v ∘ A) (g ∘ A) (lift w)) {x : Ambient n} (hx : x ≠ 0) :
    lift w x = lift u (A x) := by
  have he := hw.unique (hu.move A) hk hq (fun y hy => hv _ ((A.norm_map y).trans hy))
    (fun y hy => hg _ ((A.norm_map y).trans hy))
  have hp := he (point x hx) (norm_sphere_point _)
  have hn := norm_pos_iff.mpr hx
  calc
    lift w x = lift w (point x hx) := by rw [lift_point w hx,lift_coe]
    _ = lift u (A (point x hx)) := hp
    _ = lift u (A x) := by
      conv_rhs => rw [← point_mul hx,map_smul,(lift_ray u).scale _ hn]

theorem rotated_hessian (hu : Auxiliary k q v g (lift u)) (hv : Positive v) (hg : Positive g)
    (hk : k ≤ n) (hq : 0 < q) (A : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (hw : Auxiliary k q (v ∘ A) (g ∘ A) (lift w)) (p : RoundSphere n) :
    fderiv ℝ (fderiv ℝ (lift u)) (A p) = transform (asMap A.symm) (hessian w p) := by
  have he : lift w =ᶠ[𝓝 p.val] lift u ∘ asMap A :=
    (eventually_ne_nhds (point_ne p)).mono fun _ hz => lifted_equality hu hv hg hk hq A hw hz
  have hn : asMap A p ≠ 0 := norm_ne_zero_iff.mp
    (((A.norm_map p.val).trans (norm_sphere_point p)).trans_ne one_ne_zero)
  rw [← second_coe,he.fderiv.fderiv_eq]
  ext v w
  rw [transform_apply,deriv₂_comp (asMap A).contDiff.contDiffAt (lift_reg u hn)]
  simp [ContinuousLinearMap.fderiv]

theorem recover_hessian (hu : Auxiliary k q v g (lift u)) (hv : Positive v) (hg : Positive g)
    (hk : k ≤ n) (hq : 0 < q) (p : RoundSphere n) {x : Ambient n} (hx : x ≠ 0)
    (hw : Auxiliary k q (v ∘ turn p x) (g ∘ turn p x) (lift w)) :
    fderiv ℝ (fderiv ℝ (lift u)) x =
      (‖x‖⁻¹ ^ 2 : ℝ) • transform (unturn p x) (hessian w p) := by
  have hh := rotated_hessian hu hv hg hk hq (rotation p x) hw p
  rw [rotation_point p hx] at hh
  have he := (lift_ray u).second (point_ne (point x hx)) (norm_pos_iff.mpr hx)
  rw [point_mul hx] at he
  rw [he]
  exact congrArg ((‖x‖⁻¹ ^ 2 : ℝ) • ·) hh

def reconstruct (p : RoundSphere n) (z : Ambient n × C2 n α) : Hess n :=
  (‖z.1‖⁻¹ ^ 2 : ℝ) • transform (unturn p z.1) (hessian z.2 p)

theorem reconstruct_smooth (p : RoundSphere n) (u : C2 n α) :
    ContDiffAt ℝ ∞ (reconstruct p) (p.val,u) := by
  have hh : ContDiff ℝ ∞ (fun w : C2 n α => hessian w p) := by
    simpa only [Function.comp_def,HolderSpace.evalCLM_apply] using
      (HolderSpace.evalCLM p).contDiff.comp hessian.contDiff (n:=∞) (𝕜:=ℝ)
  have hr := (unturn_smooth p).comp (p.val,u) contDiffAt_fst
  have ht := (transform_smooth n).contDiffAt.comp (p.val,u)
    (hr.prodMk (hh.contDiffAt.comp (p.val,u) contDiffAt_snd))
  exact (((contDiffAt_fst.norm ℝ (point_ne p)).inv
    (norm_ne_zero_iff.mpr (point_ne p))).pow 2).smul ht

end PrescribedLp.Spherical
