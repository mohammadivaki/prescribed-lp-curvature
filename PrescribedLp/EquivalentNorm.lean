import PrescribedLp.PostFour
import PrescribedLp.JetNorm
import PrescribedLp.Theorem25

/-! # Equivalence with the usual C⁴ norm on the sphere

The Hölder norm of the second derivative in the definition of the space is
controlled by the third derivative. The equivalence constants do not depend
on the auxiliary Hölder exponent.
-/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

variable {φ : ℝ → ℝ} {w : C4 n α} {U : Set ℝ}

open PrescribedLp.Uniform
open scoped Manifold

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

def restrict4 (n : ℕ) (α : ℝ≥0) (u : C4 n α) (p : RoundSphere n) : ℝ := realize4 n α u p

theorem restrict4_extend (u : C4 n α) :
    sphereExtend (restrict4 n α u) = realize4 n α u := by
  have he : restrict4 n α u = value (embed4 n α u).val :=
    funext fun p => lift_coe (embed4 n α u).val p
  rw [he]
  exact (lift_eq _).symm

theorem restrict4_bijective (hα : α ≤ 1) (f : RoundSphere n → ℝ) :
    (ContMDiff (𝓡 n) 𝓘(ℝ) 4 f ∧ ∀ x, f (-x) = f x) ↔
      ∃! u, restrict4 n α u = f := by
  constructor
  · rintro ⟨hd,he⟩
    have hc : EK.Smooth 4 (sphereExtend f) :=
      fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hd _)
    have hh : SymmetricData (sphereExtend f) := by
      intro x hx
      let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      change sphereExtend f (-p : RoundSphere n) = sphereExtend f p
      rw [sphereExtend_coe,sphereExtend_coe,he]
    obtain ⟨u,hu⟩ := four_of_even hα hh hc
    have hr : restrict4 n α u = f := funext fun p => (hu p).trans (sphereExtend_coe f p)
    exact ⟨u,hr,fun y hy => realize4_inj (congrFun (hy.trans hr.symm))⟩
  · rintro ⟨u,rfl,_⟩
    refine ⟨fun p => ?_,fun p => read_even (embed4 n α u) _ (norm_sphere_point p)⟩
    apply ContMDiffAt.comp _ _ (contMDiff_coe_sphere p)
    exact (realize4_smooth u (point_ne p)).contMDiffAt

theorem norm_comparison (hα : α ≤ 1) (u : C4 n α) :
    SphereNormLE 4 (restrict4 n α u) ‖u‖ ∧
      ∀ M, 0 ≤ M → SphereNormLE 4 (restrict4 n α u) M → ‖u‖ ≤ 9*M := by
  have hc : SphereBound 4 (realize4 n α u) ‖u‖ := read4_bound (asJet u)
  unfold SphereNormLE
  rw [restrict4_extend]
  refine ⟨hc.bound,fun M hM hm => ?_⟩
  have h : SphereBound 4 (realize4 n α u) M := ⟨hc.scale,hc.smooth,hm⟩
  have hl : ‖embed4 n α u‖ ≤ 9*M :=
    jet_norm_of_sphereBound hα hM (u:=(embed4 n α u).val) (h.lower (by norm_num))
  have h₃ : ‖orderThree n α u‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro p
    have hh := hm 3 (by norm_num) _ (norm_sphere_point p)
    rw [show 3 = 1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at hh
    rw [← realize4_three]
    exact hh
  have h₄ : ‖orderFour n α u‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro p
    have hh := hm 4 le_rfl _ (norm_sphere_point p)
    rw [show 4 = 1+1+1+1 from rfl,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
      ← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hh
    rw [← realize4_four]
    exact hh
  rw [← (inspect4 n α).norm_map u,Prod.norm_def,Prod.norm_def]
  exact max_le hl ((max_le h₃ h₄).trans (by linarith))

end PrescribedLp.Spherical
