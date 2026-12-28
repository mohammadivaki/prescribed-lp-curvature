import PrescribedLp.HolderModel
import PrescribedLp.SphereSchauder

/-! # Evaluation and realization of spherical Hölder functions -/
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


namespace HolderModel

variable (M : HolderModel n m 0 α ℝ)

def read (z : M.E) := radial 0 (M.inc z)

@[simp] theorem read_apply (z : M.E) (p : RoundSphere n) : M.read z p = M.inc z p :=
  radial_coe _ _ _

theorem regular (z : M.E) : ClassOn m α (M.read z) :=
  (M.range_iff _).mp ⟨z,rfl⟩

theorem ray (hm : 2 ≤ m) (z : M.E) : Ray (M.read z) := by
  refine ⟨?_,fun _ hx => (radial_smooth (M.regular z) hx).of_le (by exact_mod_cast hm)⟩
  intro a ha y
  simp only [read,radial,pow_zero,one_smul,sphereExtend_smul_of_pos _ ha]

theorem realize {u : Ambient n → ℝ} (hα : 0 < α) (hα' : α ≤ 1) (hu : ClassOn m α u) :
    ∃ z : M.E, ∀ p : RoundSphere n, M.inc z p = u p := by
  obtain ⟨v,hv⟩ := hu.field hα hα'
  obtain ⟨z,hz⟩ := (M.range_iff v).mpr (hu.radial hα hα' hv 0)
  exact ⟨z,fun p => by rw [hz,hv]⟩

theorem match_lift {z : M.E} {U : C2 n α} (h : M.inc z = value U) :
    ∀ x, x ≠ 0 → lift U x = M.read z x := by
  intro x hx
  rw [lift_eq,read,h,radial,pow_zero,one_smul]

theorem exists_two (hm : 3 ≤ m) (hα' : α ≤ 1) (z : M.E) :
    ∃ U : C2 n α, M.inc z = value U ∧ ClassOn m α (lift U) := by
  obtain ⟨U,hU⟩ := (M.ray (by omega) z).exists_lift_smooth hα' fun _ hx =>
    (M.regular z _ hx).cont.of_le (by exact_mod_cast hm)
  refine ⟨U,HolderSpace.ext ?_,fun x hx => ((M.regular z) x hx).congr
    ((eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).mono hU)⟩
  intro p
  rw [← M.read_apply,← lift_coe,hU _ (point_ne p)]

end HolderModel

end PrescribedLp.Spherical
