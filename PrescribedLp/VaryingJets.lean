import PrescribedLp.HolderGraph

/-! # Smooth parameter dependence of spatial derivatives

A family varies smoothly through order m if its restrictions to the unit
sphere, together with the restrictions of its spatial derivatives through
order m, depend smoothly on the parameter in the Hölder norm.
-/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform
variable {j : ℕ} {x : Ambient n}
  {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {z : Z}
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 12
variable {A : Z → Ambient n → Y} {B : Z → Ambient n → W}

def VariesOnSphere (α : ℝ≥0) (z : Z) (A : Z → Ambient n → Y) : Prop :=
  ∃ g : Z → H n α Y, ContDiffAt ℝ ∞ g z ∧
    ∀ᶠ t in 𝓝 z, ∀ p : RoundSphere n, g t p = A t p

def Varies (α : ℝ≥0) (z : Z) (m : ℕ) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Z → Ambient n → Y) : Prop :=
  match m with
  | 0 => VariesOnSphere α z A ∧ ∀ᶠ t in 𝓝 z, ClassOn 0 α (A t)
  | r+1 => VariesOnSphere α z A ∧ (∀ᶠ t in 𝓝 z, ClassOn (r+1) α (A t)) ∧
      Varies α z r (fun t => fderiv ℝ (A t))

theorem Varies.value (h : Varies α z m A) : VariesOnSphere α z A := by
  cases m <;> exact h.1

theorem Varies.regular (h : Varies α z m A) : ∀ᶠ t in 𝓝 z, ClassOn m α (A t) := by
  cases m with
  | zero => exact h.2
  | succ => exact h.2.1

theorem Varies.deriv (h : Varies α z (m+1) A) :
    Varies α z m (fun t => fderiv ℝ (A t)) := h.2.2

theorem VariesOnSphere.congr {B : Z → Ambient n → Y} (h : VariesOnSphere α z A)
    (he : ∀ᶠ t in 𝓝 z, ∀ x : Ambient n, ‖x‖ = 1 → B t =ᶠ[𝓝 x] A t) :
    VariesOnSphere α z B := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [hg',he] with t ht ht' p
  exact (ht p).trans (ht' _ (norm_sphere_point p)).eq_of_nhds.symm

theorem Varies.congr {B : Z → Ambient n → Y} (h : Varies α z m A)
    (he : ∀ᶠ t in 𝓝 z, ∀ x : Ambient n, ‖x‖ = 1 → B t =ᶠ[𝓝 x] A t) :
    Varies α z m B := by
  induction m generalizing Y with
  | zero =>
    exact ⟨h.value.congr he,(h.regular.and he).mono fun _ ht x hx => (ht.1 x hx).congr (ht.2 x hx)⟩
  | succ m ih =>
    refine ⟨h.value.congr he,(h.regular.and he).mono fun _ ht x hx => (ht.1 x hx).congr (ht.2 x hx),
      ih h.deriv ?_⟩
    filter_upwards [he] with t ht x hx
    exact (ht _ hx).fderiv

theorem Varies.const (hα : 0 < α) (hα' : α ≤ 1) (z : Z) (hf : ClassOn m α f) :
    Varies α z m (fun _ => f) := by
  have hv : VariesOnSphere α z (fun _ => f) := by
    obtain ⟨g,hg⟩ := hf.field hα hα'
    exact ⟨fun _ => g,contDiffAt_const,Eventually.of_forall fun _ => hg⟩
  induction m generalizing Y with
  | zero => exact ⟨hv,Eventually.of_forall fun _ => hf⟩
  | succ m ih =>
    refine ⟨hv,Eventually.of_forall fun _ => hf,?_⟩
    have hd : ClassOn m α (fderiv ℝ f) := fun x hx => (hf _ hx).deriv
    obtain ⟨g,hg⟩ := hd.field hα hα'
    exact ih hd ⟨fun _ => g,contDiffAt_const,Eventually.of_forall fun _ => hg⟩

theorem Varies.down (hα' : α ≤ 1) (h : Varies α z (m+1) A) :
    Varies α z m A := by
  have hc : ∀ᶠ t in 𝓝 z, ClassOn m α (A t) := h.regular.mono fun _ ht x hx =>
    HolderRegularAt.of_contDiff (NNReal.coe_le_coe.mpr hα') (ht x hx).cont
  induction m generalizing Y with
  | zero => exact ⟨h.value,hc⟩
  | succ m ih =>
    refine ⟨h.value,hc,ih h.deriv ?_⟩
    exact hc.mono fun _ ht x hx => (ht _ hx).deriv

theorem Varies.lower (h : Varies α z m A) (hα' : α ≤ 1) {r : ℕ} (hr : r ≤ m) :
    Varies α z r A := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (h.down hα')

end PrescribedLp.Spherical
