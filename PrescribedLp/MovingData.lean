import PrescribedLp.ReadOperator
import PrescribedLp.Homotopy

/-! # Joint dependence on the data and the rotation -/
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

def memberAt (n : ℕ) (γ : ℝ≥0) :
    H n γ (Z →L[ℝ] ℝ) →L[ℝ] Z →L[ℝ] H n γ ℝ :=
  ((ContinuousLinearMap.compL ℝ Z (H n γ Z) (H n γ ℝ)).flip HolderSpace.constL) ∘L
    (ContinuousLinearMap.id ℝ (Z →L[ℝ] ℝ)).compHolder₂

@[simp] theorem memberAt_apply (a : H n γ (Z →L[ℝ] ℝ)) (p : RoundSphere n) (w : Z) :
    memberAt n γ a w p = a p w := by simp [memberAt]

def reading (b : Z →L[ℝ] Even n α) := sample0 ((even n α).subtypeL ∘L b)

theorem reading_eq (hx : x ≠ 0) : reading b x z = read n α (b z) x :=
  sample0_eq _ hx z

def movingData (hγ : γ ≤ 1) (g : Ambient n → ℝ) (τ : Z →L[ℝ] ℝ) (b : Z →L[ℝ] Even n α)
    (p : RoundSphere n) (u : Z × Ambient n) : Pair n γ :=
  (expValue (memberAt n γ (pull hγ (reading b) (turn p u.2)) u.1),
    interpolate (pull hγ g (turn p u.2)) (τ u.1))

theorem moving_smooth (hγ : γ ≤ 1) (hγβ : γ < β) (hβ : β ≤ 1)
    (hb : ClassOn m β (reading b)) (hg : ClassOn m β g) (p : RoundSphere n) :
    ContDiffAt ℝ m (movingData hγ g τ b p) (z,p.val) := by
  have ht : ContDiffAt ℝ m (fun u : Z × Ambient n => turn p u.2) (z,p.val) :=
    ((turn_smooth p).comp (z,p.val) contDiffAt_snd).of_le (by simp)
  have hw := ((show ContDiffAt ℝ m (pull hγ (reading b)) (turn p p) by
    rw [turn_self]; exact (pull_holder hγ hγβ hβ hb).cont).comp (z,p.val) ht)
  have hg' := ((show ContDiffAt ℝ m (pull hγ g) (turn p p) by
    rw [turn_self]; exact (pull_holder hγ hγβ hβ hg).cont).comp (z,p.val) ht)
  have hv := ((memberAt (Z:=Z) n γ).contDiff.contDiffAt.comp (z,p.val) hw).clm_apply
    contDiffAt_fst
  have hf : ContDiffAt ℝ m (fun u : Z × Ambient n => τ u.1) (z,p.val) :=
    τ.contDiff.contDiffAt.comp _ contDiffAt_fst
  exact (((expValue_smooth _).1.of_le (m:=m) (by simp)).comp _ hv).prodMk
    ((hf.smul hg').add (HolderSpace.constL.contDiff.contDiffAt.comp _
      (contDiffAt_const.sub hf)))

theorem moving_matches (hγ : γ ≤ 1) (hγβ : γ < β) (hβ : β ≤ 1)
    (hb : ClassOn m β (reading b)) (hg : ClassOn m β g) (p : RoundSphere n) :
    ∀ᶠ x in 𝓝 p.val, ∀ z, Matches (movingData hγ g τ b p (z,x))
      ((Real.exp ∘ read n α (b z)) ∘ turn p x) (blend g (τ z) ∘ turn p x) := by
  have ht : Tendsto (turn p) (𝓝 p.val) (𝓝 1) := by
    simpa using (turn_smooth p).continuousAt.tendsto
  filter_upwards [ht.eventually (pull_near hγ hγβ (holder_zero_of_higher hβ hb)),
    ht.eventually (pull_near hγ hγβ (holder_zero_of_higher hβ hg))] with x hx hx' z
  constructor
  · intro y
    have hne : turn p x y ≠ 0 :=
      norm_ne_zero_iff.mp (((rotation p x).norm_map y.val).trans_ne
        ((norm_sphere_point y).trans_ne one_ne_zero))
    simp only [movingData,(expValue_smooth _).2,memberAt_apply,hx y,reading_eq hne,
      Function.comp_apply]
  · intro y
    simp only [movingData,interpolate,HolderSpace.add_apply,HolderSpace.smul_apply,
      HolderSpace.const_apply,hx' y,Function.comp_apply,blend,smul_eq_mul]

end PrescribedLp.Spherical
