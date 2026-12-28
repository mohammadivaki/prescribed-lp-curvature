import PrescribedLp.UniformOperations
import PrescribedLp.SphereC2

/-! # Evaluation in the family parameter in a smaller Hölder space -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}

def member (t : K) : H n β (Seq ℝ) →L[ℝ] H n β ℝ :=
  HolderSpace.compLeftL (ContinuousMap.evalCLM ℝ t)

theorem member_apply (t : K) (f : H n β (Seq ℝ)) (p : RoundSphere n) :
    member t f p = f p t := by rw [member,HolderSpace.compLeftL_apply]; rfl

theorem member_norm (t : K) (f : H n β (Seq ℝ)) : ‖member t f‖ ≤ ‖f‖ := by
  have he : ‖ContinuousMap.evalCLM ℝ (M:=ℝ) t‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      rw [one_mul]; exact a.norm_coe_le_norm t
  exact ((member t).le_of_opNorm_le ((HolderSpace.norm_compLeftL_le _).trans he) f).trans_eq
    (one_mul _)

theorem member_continuous (h : α < β) (f : H n β (Seq ℝ)) :
    Continuous (fun t => HolderSpace.inclusionL h.le (member t f)) := by
  let L : H n β ℝ →L[ℝ] H n α ℝ := HolderSpace.inclusionL h.le
  let B := closure (L '' closedBall 0 ‖f‖)
  have hc : IsCompact B := (HolderSpace.isCompactOperator_inclusionL h).isCompact_closure_image_closedBall _
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hc
  let u : K → B := fun t => ⟨L (member t f),
    subset_closure (mem_image_of_mem L (mem_closedBall_zero_iff.mpr (member_norm t f)))⟩
  let J : B → RoundSphere n → ℝ := fun a p => a.val p
  have hj : Continuous J := continuous_pi fun p =>
    (HolderSpace.evalCLM (α:=α) (Y:=ℝ) p).continuous.comp continuous_subtypeVal
  have hi : Function.Injective J := fun _ _ he => Subtype.ext (HolderSpace.ext (congrFun he))
  have hu : Continuous u := by
    apply (hj.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro p
    have he : (fun t => (J ∘ u) t p) = (fun t => f p t) := funext fun t => member_apply t f p
    rw [he]
    exact (f p).continuous
  exact continuous_subtypeVal.comp hu

def transpose (h : α < β) : H n β (Seq ℝ) →L[ℝ] Seq (H n α ℝ) :=
  let L : H n β (Seq ℝ) →ₗ[ℝ] Seq (H n α ℝ) :=
    { toFun := fun f => ⟨_,member_continuous h f⟩
      map_add' := fun f g => ContinuousMap.ext fun t => by
        change HolderSpace.inclusionL h.le (member t (f+g)) = _
        rw [map_add,map_add]; rfl
      map_smul' := fun c f => ContinuousMap.ext fun t => by
        change HolderSpace.inclusionL h.le (member t (c • f)) = _
        rw [map_smul,map_smul]; rfl }
  L.mkContinuous 3 (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    ((HolderSpace.inclusionL h.le).le_of_opNorm_le (HolderSpace.norm_inclusionL_le_three _)
      (member t f)).trans (mul_le_mul_of_nonneg_left (member_norm t f) (by norm_num)))

theorem transpose_apply (h : α < β) (f : H n β (Seq ℝ)) (t : K) (p : RoundSphere n) :
    transpose h f t p = f p t := member_apply t f p

end PrescribedLp.Uniform
