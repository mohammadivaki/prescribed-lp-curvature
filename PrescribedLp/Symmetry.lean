import PrescribedLp.Height
import PrescribedLp.TraceRadii

/-! # Evenness of the solution of (3.2) for even data -/

open PrescribedLp.ChouWang
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {q : ℝ} {v f s : Ambient n → ℝ} {x : Ambient n}

theorem arc_antipode (s : Ambient n → ℝ) (x u : Ambient n) :
    (fun y => s (-y)) ∘ arc x u = s ∘ arc (-x) (-u) := by
  ext t
  simp [arc, add_comm]

theorem Regular.antipode (hs : Regular s) : Regular (fun y => s (-y)) := by
  constructor
  · intro y hy
    exact (hs.1 (-y) (by rwa [norm_neg])).comp (continuousAt_id.neg)
  · intro y u hy hu hyu
    rw [arc_antipode]
    exact hs.2 _ _ (by rwa [norm_neg]) (by rwa [norm_neg]) (by simp [hyu])

theorem Auxiliary.antipode (hs : Auxiliary k q v f s)
    (hev : SymmetricData v) (hef : SymmetricData f) :
    Auxiliary k q v f (fun y => s (-y)) := by
  refine ⟨hs.1.antipode, fun y hy => hs.2.1 _ (by rwa [norm_neg]), fun y hy => ?_⟩
  obtain ⟨r, hr, hp, he⟩ := hs.2.2 (-y) (by rwa [norm_neg])
  rw [hev _ hy, hef _ hy] at he
  refine ⟨r, ?_, hp, he⟩
  have ht : tang (-y) = tang y := by
    ext u
    simp [mem_tang]
  have hr' : HasRadii y (radiiForm s v (-y)) r := by
    simpa only [HasRadii, rayBounds, ht] using hr
  apply hr'.congr
  intro u _ _
  rw [← radiiForm_neg s v (-y) u]
  simp only [radiiForm, arc_antipode, hev _ hy]

theorem Auxiliary.even_of_data (hs : Auxiliary k q v f s) (hk : k ≤ n)
    (hq : 0 < q) (hv : Positive v) (hf : Positive f)
    (hev : SymmetricData v) (hef : SymmetricData f) : SymmetricData s :=
  (hs.antipode hev hef).unique hs hk hq hv hf

end PrescribedLp
