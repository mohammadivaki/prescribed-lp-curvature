import PrescribedLp.CompositionBounds
import PrescribedLp.PathData
import PrescribedLp.FixedEquation
import PrescribedLp.Bootstrap

/-! # The two right hand sides in the degree argument -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Uniform

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

open NormedSpace

theorem Problem.data (h : Problem k q g d) :
    ∃ a M, 0 < a ∧ 0 < M ∧ ∀ t ∈ Icc (0:ℝ) 1, Datum 4 (blend g t ∘ NormedSpace.normalize) a M :=
  path_data (fun t _ => blend_regular h.regular t) (fun _ ht => blend_pos h.positive ht)

theorem original_data (hk : k ≤ n) (hf : Positive f) (hd : EK.Smooth 4 f) :
    ∃ a M, 0 < a ∧ 0 < M ∧ ∀ t ∈ Icc (0:ℝ) 1,
      Datum 4 (pathDatum k f t ∘ NormedSpace.normalize) a M :=
  path_data (fun t _ x hx => ((blend_regular (rootDatum_smooth hk hf hd) t x hx).pow k).div_const _)
    (fun _ ht => pathDatum_positive hk hf ht)

theorem original_prescribed (hk0 : 0 < k) (hk : k ≤ n) (hf : Positive f)
    (ht : t ∈ Icc (0:ℝ) 1) (he : SymmetricData s)
    (hs : Auxiliary k (exponent k p) s (blend (rootDatum k f) t) s) :
    Prescribed k p (pathDatum k f t ∘ NormedSpace.normalize) s := by
  have hp : Positive (pathDatum k f t ∘ NormedSpace.normalize) := fun x hx => by
    rw [Function.comp_apply,on_unit hx]
    exact pathDatum_positive hk hf ht _ hx
  apply (prescribed_iff_auxiliary hk0.ne' hk hp he).mpr
  refine ⟨hs.1,hs.2.1,fun x hx => ?_⟩
  have hr : rootDatum k (pathDatum k f t ∘ NormedSpace.normalize) x = blend (rootDatum k f) t x := by
    rw [rootDatum,Function.comp_apply,on_unit hx]
    exact pathDatum_root hk0.ne' hk hf ht hx
  rw [hr]
  exact hs.2.2 x hx

end PrescribedLp.Spherical
