import PrescribedLp.SphereJets
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-! # Evaluation and compact inclusion of the spherical Hölder spaces -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical

variable {α β : ℝ≥0} {n : ℕ} {x : Ambient n}

def value : C2 n α →L[ℝ] H n α ℝ := valL ∘L (space n α).subtypeL
def gradient : C2 n α →L[ℝ] H n α (Form n) := gradL ∘L (space n α).subtypeL
def hessian : C2 n α →L[ℝ] H n α (Hess n) := hessL ∘L (space n α).subtypeL

def lift : C2 n α →ₗ[ℝ] (Ambient n → ℝ) where
  toFun u := radial 0 (value u)
  map_add' u v := by rw [map_add,radial_add]
  map_smul' t u := by rw [map_smul,radial_smul]; rfl

theorem lift_eq (u : C2 n α) : lift u = sphereExtend (value u : RoundSphere n → ℝ) := by
  ext x
  change radial 0 _ x = _
  simp [radial]

@[simp] theorem lift_coe (u : C2 n α) (p : RoundSphere n) : lift u p = value u p := by
  rw [lift_eq,sphereExtend_coe]

theorem lift_point (u : C2 n α) (hx : x ≠ 0) : lift u x = value u (point x hx) := by
  rw [lift_eq,sphereExtend_of_ne_zero _ hx]
  rfl

theorem first (u : C2 n α) (hx : x ≠ 0) :
    fderiv ℝ (lift u) x = radial 1 (gradient u) x := (u.prop x hx).1.fderiv

theorem second (u : C2 n α) (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (lift u)) x = radial 2 (hessian u) x := by
  have he : fderiv ℝ (lift u) =ᶠ[𝓝 x] radial 1 (gradient u) :=
    (eventually_ne_nhds hx).mono fun _ hy => first u hy
  rw [he.fderiv_eq]
  exact (u.prop x hx).2.fderiv

theorem lift_reg (u : C2 n α) (hx : x ≠ 0) : ContDiffAt ℝ 2 (lift u) x := by
  have hc : ContDiffAt ℝ 0 (radial 2 (hessian u)) x :=
    contDiffAt_zero.mpr ⟨{0}ᶜ,eventually_ne_nhds hx,
      fun _ hy => (radial_cont _ _ hy).continuousWithinAt⟩
  have hg : ContDiffAt ℝ 1 (radial 1 (gradient u)) x :=
    (contDiffAt_succ_iff_hasFDerivAt (n:=0)).mpr
      ⟨_,⟨{0}ᶜ,eventually_ne_nhds hx,fun y hy => (u.prop y hy).2⟩,hc⟩
  exact (contDiffAt_succ_iff_hasFDerivAt (n:=1)).mpr
    ⟨_,⟨{0}ᶜ,eventually_ne_nhds hx,fun y hy => (u.prop y hy).1⟩,hg⟩

theorem first_coe (u : C2 n α) (p : RoundSphere n) :
    fderiv ℝ (lift u) p = gradient u p := by rw [first u (point_ne p),radial_coe]

theorem second_coe (u : C2 n α) (p : RoundSphere n) :
    fderiv ℝ (fderiv ℝ (lift u)) p = hessian u p := by rw [second u (point_ne p),radial_coe]

theorem jet_at (u : C2 n α) (p : RoundSphere n) :
    u.val p = (lift u p, fderiv ℝ (lift u) p, fderiv ℝ (fderiv ℝ (lift u)) p) := by
  rw [lift_coe,first_coe,second_coe]
  simp [value,gradient,hessian]

theorem value_inj : Function.Injective (value (n:=n) (α:=α)) := by
  intro u v huv
  have he : lift u = lift v := by rw [lift_eq,lift_eq,huv]
  apply Subtype.ext
  apply HolderSpace.ext
  intro p
  rw [jet_at,jet_at,he]

theorem ext {u v : C2 n α} (h : ∀ p : RoundSphere n, lift u p = lift v p) : u = v :=
  value_inj (HolderSpace.ext (fun p => by simpa only [lift_coe] using h p))

theorem val_bound (u : C2 n α) (p : RoundSphere n) : |lift u p| ≤ ‖u‖ := by
  have h := u.val.norm_apply_le p
  rw [jet_at,Prod.norm_def] at h
  exact (Real.norm_eq_abs _).ge.trans ((le_max_left _ _).trans h)

theorem grad_bound (u : C2 n α) (p : RoundSphere n) : ‖gradient u p‖ ≤ ‖u‖ := by
  have h := u.val.norm_apply_le p
  rw [jet_at,first_coe,Prod.norm_def,Prod.norm_def] at h
  exact (le_max_left _ _).trans ((le_max_right _ _).trans h)

theorem hess_bound (u : C2 n α) (p : RoundSphere n) : ‖hessian u p‖ ≤ ‖u‖ := by
  have h := u.val.norm_apply_le p
  rw [jet_at,second_coe,Prod.norm_def,Prod.norm_def] at h
  exact (le_max_right _ _).trans ((le_max_right _ _).trans h)

theorem radial_inclusion {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : β ≤ α) (u : H n α Y) (j : ℕ) :
    radial j (HolderSpace.inclusionL h u) = radial j u := by
  have he : (HolderSpace.inclusionL h u : RoundSphere n → Y) = u :=
    funext fun _ => HolderSpace.inclusionL_apply _ _ _
  unfold radial
  rw [he]

theorem jets_inclusion (h : β ≤ α) (u : C2 n α) :
    HolderSpace.inclusionL h u.val ∈ space n β := by
  intro x hx
  have he : valL (HolderSpace.inclusionL h u.val) = HolderSpace.inclusionL h (valL u.val) :=
    HolderSpace.ext fun p => by simp
  have hg : gradL (HolderSpace.inclusionL h u.val) = HolderSpace.inclusionL h (gradL u.val) :=
    HolderSpace.ext fun p => by simp
  have hh : hessL (HolderSpace.inclusionL h u.val) = HolderSpace.inclusionL h (hessL u.val) :=
    HolderSpace.ext fun p => by simp
  rw [he,hg,hh,radial_inclusion,radial_inclusion,radial_inclusion]
  exact u.prop x hx

def inclusion (h : β ≤ α) : C2 n α →L[ℝ] C2 n β :=
  (HolderSpace.inclusionL h ∘L (space n α).subtypeL).codRestrict (space n β) (jets_inclusion h)

@[simp] theorem inclusion_at (h : β ≤ α) (u : C2 n α) (p : RoundSphere n) :
    (inclusion h u).val p = u.val p := HolderSpace.inclusionL_apply h u.val p

@[simp] theorem inclusion_lift (h : β ≤ α) (u : C2 n α) :
    lift (inclusion h u) = lift u := by
  rw [lift_eq,lift_eq]
  have hv : (value (inclusion h u) : RoundSphere n → ℝ) = value u := by
    funext p
    simp [value]
  rw [hv]

theorem inclusion_compact (h : β < α) : IsCompactOperator (inclusion (n:=n) h.le) := by
  have hc := (HolderSpace.isCompactOperator_inclusionL (X:=RoundSphere n) (Y:=Jet n) h).comp_clm
    (space n α).subtypeL
  exact hc.codRestrict (jets_inclusion h.le) (space_closed _ _)

end PrescribedLp.Spherical
