import PrescribedLp.OperatorPath
import PrescribedLp.AuxiliaryTheorem

/-! # The isomorphisms along (3.3) and their Fredholm index -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 1050000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}

open scoped Manifold
open Bundle CovariantDerivative InnerProductSpace Finset
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)

/-- At each t the unique solution of (3.3) has an invertible linearization
from C^{5,α} to C^{3,α}. At t = 0 the second order term is Δ/n. -/
theorem linearized_3_3_at (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : EK.Smooth 4 v) (hg' : EK.Smooth 4 g) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ s, Auxiliary k q (blend v t) (blend g t) s ∧ Ray s ∧ ClassOn 5 α s ∧
      (∀ w, Auxiliary k q (blend v t) (blend g t) w → ∀ x, ‖x‖ = 1 → s x = w x) ∧
      ∃ L : E.E ≃L[ℝ] F.E,
        (∀ w (p : RoundSphere n),
          F.read (L w) p = linearized k q (blend v t) (blend g t) s (E.read w) p) ∧
        L.toContinuousLinearMap.IsFredholm ∧ L.toContinuousLinearMap.index = 0 ∧
        (t = 0 → ∀ w (p : RoundSphere n), F.read (L w) p =
          (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (E.read w ∘ Subtype.val) p -
            q * E.read w p) := by
  have ht₁ := blend_pos hv ht
  have ht₂ := blend_pos hg ht
  have hd₁ := smooth_data_path hv' t
  have hd₂ := smooth_data_path hg' t
  obtain ⟨s,he,hr,hu,hc⟩ := theorem_3_3 hk0 hk hq ht₁ ht₂ hd₁ hd₂
  have hs := (hc α (NNReal.coe_pos.mpr hα) (NNReal.coe_lt_coe.mpr hα')).1
  have ha := NNReal.coe_le_coe.mpr hα'.le
  obtain ⟨L,hL⟩ := linearized_equivalence E F hk0 hk (zero_lt_one.trans hq) hα hα'
    ht₁ ht₂ (ClassOn.of_smooth ha hd₁) (ClassOn.of_smooth ha hd₂) hs hr he
  refine ⟨s,he,hr,hs,hu,L,hL,L.isFredholm,?_,?_⟩
  · exact LinearMap.index_of_bijective (f:=L.toContinuousLinearMap.toLinearMap) L.bijective
  · rintro rfl w p
    rw [hL,blend_zero,blend_zero]
    apply linearized_initial E hk0 hk q hα'.le hr
    simp only [blend_zero] at hu
    exact hu _ (auxiliary_start hk0.ne' hk q)

/-- Along the actual solutions of (3.3) the derivative is smooth in the
operator norm and has the index of the shifted Laplacian at zero. -/
theorem linearized_3_3 (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : EK.Smooth 4 v) (hg' : EK.Smooth 4 g) :
    ∃ (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
      (T : ℝ → E.E →L[ℝ] F.E), ContDiffOn ℝ ∞ T (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1,
    ∃ s, Auxiliary k q (blend v t) (blend g t) s ∧ Ray s ∧ ClassOn 5 α s ∧
      (∀ w, Auxiliary k q (blend v t) (blend g t) w → ∀ x, ‖x‖ = 1 → s x = w x) ∧
      Linearizes E F k q (blend v t) (blend g t) s (T t) ∧ (T t).IsInvertible ∧
      (T t).IsFredholm ∧ (T t).index = (T 0).index ∧ (T t).index = 0 ∧
      (t = 0 → ∀ w (p : RoundSphere n), F.read (T t w) p =
        (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (E.read w ∘ Subtype.val) p -
          q * E.read w p) := by
  let X := HolderModel.ofOrder n hα hα'.le 5 0 ℝ
  let Y := HolderModel.ofOrder n hα hα'.le 3 0 ℝ
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : ∃ L : X.E →L[ℝ] Y.E, ∃ s,
      Auxiliary k q (blend v t) (blend g t) s ∧ Ray s ∧ ClassOn 5 α s ∧
      (∀ w, Auxiliary k q (blend v t) (blend g t) w → ∀ x, ‖x‖ = 1 → s x = w x) ∧
      Linearizes X Y k q (blend v t) (blend g t) s L ∧ L.IsInvertible ∧
      L.IsFredholm ∧ L.index = 0 ∧
      (t = 0 → ∀ w (p : RoundSphere n), Y.read (L w) p =
        (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (X.read w ∘ Subtype.val) p -
          q * X.read w p) := by
    obtain ⟨s,he,hr,hs,hu,L,hL,hf,hi,h₀⟩ :=
      linearized_3_3_at X Y hk0 hk hq hα hα' hv hg hv' hg' t ht
    exact ⟨L.toContinuousLinearMap,s,he,hr,hs,hu,hL,⟨L,rfl⟩,hf,hi,h₀⟩
  choose! T hT using hh
  have hc : ContDiffOn ℝ ∞ T (Icc 0 1) := by
    apply operator_path X Y hk0 hk hq hα hα' hv hg hv' hg'
    intro t ht
    obtain ⟨s,he,hr,hs,_,hL,_⟩ := hT t ht
    exact ⟨s,he,hr,hs,hL⟩
  have hf (t) (ht : t ∈ Icc (0:ℝ) 1) : (T t).IsFredholm := by
    obtain ⟨_,_,_,_,_,_,_,hf,_⟩ := hT t ht
    exact hf
  obtain ⟨_,_,_,_,_,_,_,_,hi₀,_⟩ := hT 0 (left_mem_Icc.mpr zero_le_one)
  refine ⟨X,Y,T,hc,fun t ht => ?_⟩
  obtain ⟨s,he,hr,hs,hu,hL,hb,hf',_,h₀⟩ := hT t ht
  have hi := path_index X Y T hc.continuousOn hf ht
  exact ⟨s,he,hr,hs,hu,hL,hb,hf',hi,hi.trans hi₀,h₀⟩

end PrescribedLp.Spherical

