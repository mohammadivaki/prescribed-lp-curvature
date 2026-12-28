import PrescribedLp.UniformInclusion
import PrescribedLp.UniformCalculus
import PrescribedLp.HolderRepresentation

/-! # Rotation of a compact family of input data -/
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

def slice (F : Ambient n → Seq ℝ) (t : K) (x : Ambient n) := F x t

theorem slice_class (h : ClassOn m δ V) (hδ : 0 < δ) (hδ' : δ ≤ 1) (t : K) :
    ClassOn m δ (slice V t) := fun x hx =>
  HolderRegularAt.smooth_comp (v:=ContinuousMap.evalCLM ℝ t) (u:=V) hδ hδ'
    (ContinuousMap.evalCLM ℝ (M:=ℝ) t).contDiff.contDiffAt (h x hx)

def inputs (h : α < β) (hβ : β < 1) (V G : Ambient n → Seq ℝ)
    (R : Endom n) : Seq (Pair n α) :=
  pairL _ _ (transpose h (pull hβ.le V R),transpose h (pull hβ.le G R))

theorem inputs_near (h : α < β) (hβ : β < 1) (hv : ClassOn m 1 V) (hg : ClassOn m 1 G) :
    ∀ᶠ R in 𝓝 (1:Endom n), ∀ t,
      Matches (inputs h hβ V G R t) (slice V t ∘ R) (slice G t ∘ R) := by
  have hv' : ClassOn m (1:ℝ≥0) V := by simpa
  have hg' : ClassOn m (1:ℝ≥0) G := by simpa
  filter_upwards [pull_near hβ.le hβ (holder_zero_of_higher le_rfl hv'),
    pull_near hβ.le hβ (holder_zero_of_higher le_rfl hg')] with R hvR hgR t
  constructor
  · intro p
    rw [inputs,pairL_apply,transpose_apply,hvR]
    rfl
  · intro p
    rw [inputs,pairL_apply,transpose_apply,hgR]
    rfl

theorem inputs_class (h : α < β) (hβ : β < 1) (hv : ClassOn m 1 V) (hg : ClassOn m 1 G) :
    HolderRegularAt m (1-(β:ℝ)) (inputs h hβ V G) 1 := by
  have hδ : 0 < 1-(β:ℝ) := sub_pos.mpr (by simpa using NNReal.coe_lt_coe.mpr hβ)
  have hδ' : 1-(β:ℝ) ≤ 1 := sub_le_self _ β.2
  have he (F : Ambient n → Seq ℝ) (hf : ClassOn m 1 F) :
      HolderRegularAt m (1-(β:ℝ)) (transpose h ∘ pull hβ.le F) 1 := by
    have hu := pull_holder hβ.le hβ le_rfl (f:=F) (m:=m) (by simpa)
    rw [NNReal.coe_one] at hu
    exact HolderRegularAt.smooth_comp hδ hδ'
      ((transpose h).contDiff.contDiffAt (n:=(m:WithTop ℕ∞)+1)) hu
  exact HolderRegularAt.smooth_comp hδ hδ'
    ((pairL (H n α ℝ) (H n α ℝ)).contDiff.contDiffAt (n:=(m:WithTop ℕ∞)+1)) ((he V hv).prod (he G hg))

theorem inputs_one (h : α < β) (hβ : β < 1) (hv : ClassOn m 1 V) (hg : ClassOn m 1 G) (t : K) :
    Matches (inputs h hβ V G 1 t) (slice V t) (slice G t) :=
  (inputs_near h hβ hv hg).self_of_nhds t

end PrescribedLp.Uniform
