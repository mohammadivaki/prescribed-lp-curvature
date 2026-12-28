import PrescribedLp.UniformHolder
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # A smooth local choice of rotations -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


open NormedSpace Submodule

set_option maxHeartbeats 850000

def mirror (z : Ambient n) : Ambient n ≃ₗᵢ[ℝ] Ambient n := (ℝ ∙ z).reflection

def asMap (A : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Endom n := A.toLinearIsometry.toContinuousLinearMap

@[simp] theorem asMap_apply (A : Ambient n ≃ₗᵢ[ℝ] Ambient n) (y : Ambient n) :
    asMap A y = A y := rfl

theorem mirror_eq (z : Ambient n) :
    asMap (mirror z) =
      (2:ℝ) • ((((‖z‖ ^ 2)⁻¹ : ℝ) • innerSL ℝ z).smulRight z) - ContinuousLinearMap.id ℝ _ := by
  ext v
  rw [asMap_apply,mirror,reflection_singleton_apply]
  simp [two_smul,div_eq_mul_inv,mul_comm]

theorem mirror_smooth {z : Ambient n} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => asMap (mirror w)) z := by
  simp_rw [mirror_eq]
  have hi : ContDiffAt ℝ ∞ (fun w : Ambient n => (‖w‖ ^ 2)⁻¹) z :=
    ((contDiffAt_id.norm ℝ hz).pow 2).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  exact ((contDiffAt_const (c:=(2:ℝ))).smul ((hi.smul (show ContDiffAt ℝ ∞ (fun w : Ambient n => innerSL ℝ w) z from (innerSL ℝ (E:=Ambient n)).contDiff.contDiffAt)).smulRight
    contDiffAt_id)).sub contDiffAt_const

theorem mirror_mid {x y : Ambient n} (he : ‖x‖ = ‖y‖) : mirror (x+y) x = y := by
  have hh := Submodule.reflection_sub (v:=x) (w:=-y) (by rwa [norm_neg])
  rw [sub_neg_eq_add,Submodule.reflection_orthogonal_apply] at hh
  exact neg_injective hh

def rotation (p : RoundSphere n) (x : Ambient n) : Ambient n ≃ₗᵢ[ℝ] Ambient n :=
  (mirror (p.val + normalize p.val)).trans (mirror (p.val + NormedSpace.normalize x))

@[simp] theorem rotation_self (p : RoundSphere n) : rotation p p = LinearIsometryEquiv.refl ℝ _ := by
  ext v : 1
  exact Submodule.reflection_reflection (ℝ ∙ (p.val + NormedSpace.normalize p.val)) v

theorem rotation_point (p : RoundSphere n) {x : Ambient n} (hx : x ≠ 0) :
    rotation p x p = normalize x := by
  rw [rotation,LinearIsometryEquiv.trans_apply,normalize_eq_self_of_norm_eq_one (norm_sphere_point p),
    mirror_mid (x:=p.val) (y:=p.val) rfl]
  exact mirror_mid ((norm_sphere_point p).trans (norm_normalize hx).symm)

theorem rotation_factor (p : RoundSphere n) :
    ContDiffAt ℝ ∞ (fun x => asMap (mirror (p.val + NormedSpace.normalize x))) p.val := by
  have hn : ContDiffAt ℝ ∞ (normalize : Ambient n → Ambient n) p.val :=
    ((contDiffAt_id.norm ℝ (point_ne p)).inv (norm_ne_zero_iff.mpr (point_ne p))).smul contDiffAt_id
  have he : p.val + normalize p.val ≠ 0 := by
    rw [normalize_eq_self_of_norm_eq_one (norm_sphere_point p),← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (point_ne p)
  exact (mirror_smooth he).comp (f:=fun x => p.val + NormedSpace.normalize x) p.val (contDiffAt_const.add hn)

def turn (p : RoundSphere n) (x : Ambient n) : Endom n := asMap (rotation p x)
def unturn (p : RoundSphere n) (x : Ambient n) : Endom n := asMap (rotation p x).symm

@[simp] theorem turn_self (p : RoundSphere n) : turn p p = 1 := by rw [turn,rotation_self]; rfl

theorem turn_smooth (p : RoundSphere n) : ContDiffAt ℝ ∞ (turn p) p.val := by
  have h := (rotation_factor p).clm_comp
    (contDiffAt_const (c:=asMap (mirror (p.val + normalize p.val))))
  exact h

theorem unturn_smooth (p : RoundSphere n) : ContDiffAt ℝ ∞ (unturn p) p.val := by
  have h := (contDiffAt_const (c:=asMap (mirror (p.val + normalize p.val)))).clm_comp (rotation_factor p)
  exact h

end PrescribedLp.Spherical
