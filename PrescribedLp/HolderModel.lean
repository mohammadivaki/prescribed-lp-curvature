import PrescribedLp.HolderFields

/-! # The Banach spaces of Hölder functions on the sphere

Start with Hölder continuous fields. At each step take the closed subspace
of pairs consisting of a field and its differential. The norm is the
maximum of the Hölder norms of the successive derivatives.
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
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 12


structure HolderModel (n m j : ℕ) (α : ℝ≥0) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  inc : E →L[ℝ] H n α Y
  injective : Function.Injective inc
  range_iff : ∀ u : H n α Y, (∃ z, inc z = u) ↔ ClassOn m α (radial j u)

attribute [instance] HolderModel.group HolderModel.space HolderModel.complete

namespace HolderModel

variable (M : HolderModel n m (j+1) α (Ambient n →L[ℝ] Y))

def compatible : Submodule ℝ (H n α Y × M.E) where
  carrier := {u | ∀ x, x ≠ 0 → HasFDerivAt (radial j u.1) (radial (j+1) (M.inc u.2) x) x}
  zero_mem' := by
    intro x _
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero,radial_zero,Pi.zero_apply]
    exact hasFDerivAt_const _ _
  add_mem' := by
    intro u v hu hv x hx
    simp only [Prod.fst_add,Prod.snd_add,map_add,radial_add,Pi.add_apply]
    exact (hu x hx).add (hv x hx)
  smul_mem' := by
    intro t u hu x hx
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,radial_smul,Pi.smul_apply]
    exact (hu x hx).const_smul t

theorem closed : IsClosed (M.compatible : Set (H n α Y × M.E)) := by
  apply IsSeqClosed.isClosed
  intro a u ha hu x hx
  let r := ‖x‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hx)
  have ho : IsOpen {y : Ambient n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi : x ∈ {y : Ambient n | r < ‖y‖} := half_lt_self (norm_pos_iff.mpr hx)
  have hn (y : Ambient n) (hy : r < ‖y‖) := norm_pos_iff.mp (hr.trans hy)
  have h₀ := radial_limit ((continuous_fst.tendsto _).comp hu) j hr
  have h₁ := radial_limit ((M.inc.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp hu)) (j+1) hr
  exact hasFDerivAt_of_tendstoUniformlyOn ho h₁
    (fun i y hy => ha i y (hn y hy)) (fun _ hy => h₀.tendsto_at hy) hi

instance [CompleteSpace Y] : CompleteSpace ↥M.compatible := M.closed.completeSpace_coe

def proj : ↥M.compatible →L[ℝ] H n α Y :=
  (ContinuousLinearMap.fst ℝ _ _) ∘L M.compatible.subtypeL

theorem proj_injective : Function.Injective M.proj := by
  rintro ⟨⟨u,v⟩,hu⟩ ⟨⟨w,z⟩,hw⟩ he
  change u = w at he
  subst w
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change v = z
  apply M.injective
  apply HolderSpace.ext
  intro p
  have hd : radial (j+1) (M.inc v) p = radial (j+1) (M.inc z) p :=
    (hu p (point_ne p)).unique (hw p (point_ne p))
  simpa only [radial_coe] using hd

theorem proj_range (hα : 0 < α) (hα' : α ≤ 1) (u : H n α Y) :
    (∃ z, M.proj z = u) ↔ ClassOn (m+1) α (radial j u) := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,ha⟩,rfl⟩ x hx
    have hh := (M.range_iff _).mp ⟨b,rfl⟩
    have hd : ∀ᶠ z in 𝓝 x, HasFDerivAt (radial j a) (radial (j+1) (M.inc b) z) z :=
      (eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).mono ha
    exact raise_order (hd.mono fun _ hz => hz.differentiableAt)
      ((hh x hx).congr (hd.mono fun _ hz => hz.fderiv))
  · intro hu
    obtain ⟨v,hv,hd⟩ := hu.derivative_field hα hα'
    obtain ⟨b,rfl⟩ := (M.range_iff v).mpr hv
    exact ⟨⟨(u,b),hd⟩,rfl⟩

def next [CompleteSpace Y] (hα : 0 < α) (hα' : α ≤ 1) : HolderModel n (m+1) j α Y where
  E := ↥M.compatible
  inc := M.proj
  injective := M.proj_injective
  range_iff := M.proj_range hα hα'

def base (n j : ℕ) (hα : 0 < α) (hα' : α ≤ 1) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] : HolderModel n 0 j α Y where
  E := H n α Y
  inc := ContinuousLinearMap.id ℝ _
  injective := fun _ _ h => h
  range_iff := fun u => ⟨fun _ => class_zero_radial hα hα' _ _,fun _ => ⟨u,rfl⟩⟩

def ofOrder (n : ℕ) (hα : 0 < α) (hα' : α ≤ 1) (m j : ℕ) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] : HolderModel n m j α Y := by
  induction m generalizing j Y with
  | zero => exact base n j hα hα' Y
  | succ m ih => exact (ih (j+1) (Ambient n →L[ℝ] Y)).next hα hα'

end HolderModel

end PrescribedLp.Spherical
