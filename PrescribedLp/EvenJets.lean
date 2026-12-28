import PrescribedLp.Continuation
import PrescribedLp.Symmetry

/-! # The even Banach space in the degree argument -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


def even (n : ℕ) (α : ℝ≥0) : Submodule ℝ (C2 n α) where
  carrier := {u | SymmetricData (lift u)}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro u v hu hv x hx
    simp only [map_add,Pi.add_apply,hu x hx,hv x hx]
  smul_mem' := by
    intro a u hu x hx
    simp only [map_smul,Pi.smul_apply,hu x hx]

theorem lift_cont (p : RoundSphere n) : Continuous (fun w : C2 n α => lift w p) := by
  simp_rw [lift_coe]
  exact eval_continuous_const
where
  eval_continuous_const : Continuous (fun w : C2 n α => value w p) := by
    simpa only [Function.comp_def,HolderSpace.evalCLM_apply] using
      (HolderSpace.evalCLM p).continuous.comp (value (n:=n) (α:=α)).continuous

theorem even_closed (n : ℕ) (α : ℝ≥0) : IsClosed (even n α : Set (C2 n α)) := by
  apply IsSeqClosed.isClosed
  intro u w hu hw x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  let q : RoundSphere n := ⟨-x,mem_sphere_zero_iff_norm.mpr (by rwa [norm_neg])⟩
  exact tendsto_nhds_unique (((lift_cont q).tendsto w).comp hw)
    ((((lift_cont p).tendsto w).comp hw).congr' (Eventually.of_forall fun i => (hu i x hx).symm))

abbrev Even (n : ℕ) (α : ℝ≥0) := ↥(even n α)

instance (n : ℕ) (α : ℝ≥0) : CompleteSpace (Even n α) := (even_closed _ _).completeSpace_coe

def view (n : ℕ) (α : ℝ≥0) : Even n α →ₗᵢ[ℝ] H n α (Jet n) :=
  { toLinearMap := (space n α).subtype.comp (even n α).subtype
    norm_map' := fun _ => rfl }

def read (n : ℕ) (α : ℝ≥0) : Even n α →ₗ[ℝ] (Ambient n → ℝ) :=
  lift.comp (even n α).subtype

theorem view_apply (u : Even n α) (p : RoundSphere n) :
    view n α u p = data (read n α u) p := jet_at u.val p

theorem even_inj : Function.Injective (restrictSphere (read n α)) := by
  intro u v h
  exact Subtype.ext (ext fun p => congrFun h p)

theorem read_reg (u : Even n α) : EK.Smooth 2 (read n α u) :=
  fun x hx => lift_reg u.val (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))

theorem read_even (u : Even n α) : SymmetricData (read n α u) := u.prop

theorem unit_even (n : ℕ) (hα : α ≤ 1) :
    ∃ e : Even n α, ∀ p : RoundSphere n, read n α e p = 1 := by
  obtain ⟨u,hu⟩ := unit_exists n hα
  have he (x : Ambient n) (hx : ‖x‖ = 1) : lift u x = 1 := by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (lift_coe u p).trans (hu p)
  exact ⟨⟨u,fun x hx => (he _ (by rwa [norm_neg])).trans (he x hx).symm⟩,
    fun p => he _ (norm_sphere_point p)⟩

end PrescribedLp.Spherical
