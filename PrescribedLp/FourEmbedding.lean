import PrescribedLp.Promote
import PrescribedLp.ReadThird

/-! # The Banach space of even C⁴ functions on the sphere

The norm and vector space structure are those of the closed subspace
of compatible jets. We use a type synonym to keep the spaces of multilinear
maps out of instance search.
-/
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


def C4 (n : ℕ) (α : ℝ≥0) := Even4 n α

instance (n : ℕ) (α : ℝ≥0) : NormedAddCommGroup (C4 n α) :=
  FourClass.addGroup n α

instance (n : ℕ) (α : ℝ≥0) : NormedSpace ℝ (C4 n α) :=
  FourClass.normed n α

instance (n : ℕ) (α : ℝ≥0) : CompleteSpace (C4 n α) :=
  (inferInstance : CompleteSpace (Even4 n α))

def asJet (u : C4 n α) : Even4 n α := u

def inspect4 (n : ℕ) (α : ℝ≥0) : C4 n α →ₗᵢ[ℝ] FourData n α :=
  { toFun := fun u => (asJet u).val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }

def embed4 (n : ℕ) (α : ℝ≥0) : C4 n α →L[ℝ] Even n α :=
  { toFun := fun u => (asJet u).val.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (inspect4 n α).continuous.fst }

theorem embed4_injective : Function.Injective (embed4 n α) := by
  intro u v huv
  have he : asJet u = asJet v := down4_injective huv
  exact he

def ofEven (w : Even n α) : C4 n α := promote w

theorem ofEven_eq {w : Even n α} (h : EK.Smooth 4 (read n α w)) :
    embed4 n α (ofEven w) = w := promote_eq h

def orderThree (n : ℕ) (α : ℝ≥0) : C4 n α →ₗ[ℝ] UniformField n (Third n) where
  toFun := fun u => (asJet u).val.2.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def orderFour (n : ℕ) (α : ℝ≥0) : C4 n α →ₗ[ℝ] UniformField n (Fourth n) where
  toFun := fun u => (asJet u).val.2.2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem fields_four (n : ℕ) (α : ℝ≥0) :
    Fields (Z:=C4 n α) (embed4 n α) (orderThree n α) (orderFour n α) :=
  ⟨fun w => third_bound (asJet w), fun w => fourth_bound (asJet w), fun w => (asJet w).prop⟩

theorem compact_embed4 (n : ℕ) (hα : α < 1) : IsCompactOperator (embed4 n α) :=
  samples_compact (Z:=C4 n α) (b:=embed4 n α) hα (fields_four n α).second_class

theorem reading_four (n : ℕ) (α : ℝ≥0) :
    ClassOn 3 1 (reading (Z:=C4 n α) (embed4 n α)) :=
  (fields_four n α).read_class

end PrescribedLp.Spherical
