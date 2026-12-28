import PrescribedLp.MovingSolution
import PrescribedLp.UniformSection
import PrescribedLp.FourNorm

/-! # The third and fourth differentials as continuous fields -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ} {γ : ℝ≥0}
  {z : Z} {τ : Z →L[ℝ] ℝ} {b : Z →L[ℝ] Even n α}
open scoped FourClass

def unitPoints (n : ℕ) : C(RoundSphere n,Ambient n) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem Problem.joint_sections (h : Problem k q g d) (ht : τ z ∈ Icc (0:ℝ) 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hm : m ≤ 1) (hb : ClassOn (m+2) β (reading b))
    {a₃ : Z → UniformField n (Third n)} {a₄ : Z → UniformField n (Fourth n)}
    (he : ∀ᶠ u in 𝓝 z, ∀ p : RoundSphere n,
      a₃ u p = dRight (jointHess k q d τ b) (u,p.val) ∧
      a₄ u p = dRight (dRight (jointHess k q d τ b)) (u,p.val)) :
    ContDiffAt ℝ m a₃ z ∧ ContDiffAt ℝ m a₄ z := by
  let Q := jointHess k q d τ b
  have hh (p : RoundSphere n) : ContDiffAt ℝ (m+1+1) Q (z,p.val) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (2:WithTop ℕ∞) = 1+1 from rfl,← add_assoc] using
      h.joint_hess ht hβ hβ' (show m+2 ≤ 3 by omega) hb p
  have h₃ (p : RoundSphere n) : ContDiffAt ℝ (m+1) (dRight Q) (z,p.val) :=
    dRight_regular (m:=m+1) (by simpa using hh p)
  have h₄ (p : RoundSphere n) : ContDiffAt ℝ m (dRight (dRight Q)) (z,p.val) :=
    dRight_regular (h₃ p)
  exact ⟨uniform_section (unitPoints n) (f:=dRight Q) (fun p => (h₃ p).of_le (by simp))
    (he.mono fun u hu p => (hu p).1),
    uniform_section (unitPoints n) (f:=dRight (dRight Q)) h₄
      (he.mono fun u hu p => (hu p).2)⟩

end PrescribedLp.Spherical
