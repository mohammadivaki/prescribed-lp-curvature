import PrescribedLp.FourSpace

/-! # Instances for the space of four-jets

We name the inherited instances to keep typeclass search from repeatedly
expanding the spaces of multilinear maps.
-/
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

namespace FourClass

abbrev addGroup (n : ℕ) (α : ℝ≥0) : NormedAddCommGroup (Even4 n α) := inferInstance
abbrev normed (n : ℕ) (α : ℝ≥0) : NormedSpace ℝ (Even4 n α) := inferInstance
abbrev top (n : ℕ) (α : ℝ≥0) : TopologicalSpace (Even4 n α) := inferInstance
abbrev addData (n : ℕ) (α : ℝ≥0) : NormedAddCommGroup (FourData n α) := inferInstance
abbrev normedData (n : ℕ) (α : ℝ≥0) : NormedSpace ℝ (FourData n α) := inferInstance
abbrev addThird (n : ℕ) : NormedAddCommGroup (Third n) := inferInstance
abbrev normedThird (n : ℕ) : NormedSpace ℝ (Third n) := inferInstance
abbrev addFourth (n : ℕ) : NormedAddCommGroup (Fourth n) := inferInstance
abbrev normedFourth (n : ℕ) : NormedSpace ℝ (Fourth n) := inferInstance

attribute [scoped instance 1250] addGroup normed top addData normedData addThird normedThird
  addFourth normedFourth

end FourClass

end PrescribedLp.Spherical
