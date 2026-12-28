import PrescribedLp.TracedTo
import PrescribedLp.SphereC2

/-! # The uniform norm of a family of Hölder functions -/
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

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {F : Z → Ambient n → Y}


def uniformInclusion (n : ℕ) (α : ℝ≥0) : H n α Y →L[ℝ] C(RoundSphere n,Y) :=
  let L : H n α Y →ₗ[ℝ] C(RoundSphere n,Y) :=
    { toFun := fun u => ⟨u,u.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous 1 (fun u => (ContinuousMap.norm_le _ (by positivity)).mpr
    fun p => by rw [one_mul]; exact u.norm_apply_le p)

theorem trace_holder (L : Z →L[ℝ] H n α Y)
    (he : ∀ u, ∀ p : RoundSphere n, F u p = L u p) :
    Traced (Subtype.val : RoundSphere n → Ambient n) F z :=
  ⟨_,((uniformInclusion n α) ∘L L).differentiableAt,Eventually.of_forall
    fun u p => (he u p).symm⟩

theorem trace_step (h : Traced (Subtype.val : RoundSphere n → Ambient n) F z)
    (hd : ∀ u x, x ≠ 0 → DifferentiableAt ℝ (F u) x)
    (h' : TracedTo (Subtype.val : RoundSphere n → Ambient n) z m
      (fun u => fderiv ℝ (F u))) :
    TracedTo (Subtype.val : RoundSphere n → Ambient n) z (m+1) F :=
  ⟨h,Eventually.of_forall fun u p =>
    (eventually_ne_nhds (point_ne p)).mono fun x hx => hd u x hx,h'⟩

end PrescribedLp.Spherical
