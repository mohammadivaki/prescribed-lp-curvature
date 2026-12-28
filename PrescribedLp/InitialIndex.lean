import PrescribedLp.IndexHomotopy
import PrescribedLp.InitialLinearization

/-! # The initial index and invertibility on pages 10–11 -/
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
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxSynthPendingDepth 12
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
  {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}
  {R : (F.E × F.E) × E.E → F.E}
open Bundle CovariantDerivative InnerProductSpace Finset
variable {u : E.E} {d : F.E × F.E}

theorem HolderModel.one (M : HolderModel n m 0 α ℝ)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ a : M.E, ∀ x, ‖x‖ = 1 → M.read a x = 1 := by
  have hc : ClassOn m α (fun _ : Ambient n => (1:ℝ)) :=
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα') fun _ _ => contDiffAt_const
  obtain ⟨a,ha⟩ := M.realize hα hα' hc
  refine ⟨a,fun x hx => ?_⟩
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  exact (M.read_apply a p).trans (ha p)

theorem initial_index (hi : ∀ w, value (i w) = E.inc w)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q) (hα : 0 < α) (hα' : α < 1) :
    ∃ (z₀ : HighInput E F) (L₀ : E.E →L[ℝ] F.E),
      Admissible (lowInput E F i z₀) ∧ LinearizesAt E F k q z₀ L₀ ∧
      (∀ w (p : RoundSphere n), F.read (L₀ w) p =
        (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (E.read w ∘ Subtype.val) p -
          q * E.read w p) ∧ L₀.index = 0 := by
  obtain ⟨a,ha⟩ := E.one hα hα'.le
  obtain ⟨b,hb⟩ := F.one hα hα'.le
  have hr : Regular (E.read a) := regular_of_contDiffAt
    fun _ hx => (E.regular a _ hx).cont.of_le (by norm_num)
  have he := (auxiliary_start (n:=n) hk0.ne' hk q).replace_support hr
    (fun x hx => (ha x hx).symm)
  have hp : Positive (F.read b) := fun x hx => one_pos.trans_eq (hb x hx).symm
  have h : HighSolves E F k q (b,b) a :=
    ⟨hp,hp,he.change_data (fun _ hx => (hb _ hx).symm) (fun _ hx => (hb _ hx).symm)⟩
  have hn := hk0.trans_le hk
  have hc : ClassOn 3 α (fun _ : Ambient n => (1:ℝ)) :=
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα'.le) fun _ _ => contDiffAt_const
  have h₁ : Positive (fun _ : Ambient n => (1:ℝ)) := fun _ _ => one_pos
  obtain ⟨L,hL⟩ := linearized_equivalence E F hk0 hk hq hα hα' h₁ h₁ hc hc
    (E.regular a) (E.ray (by decide) a) he
  refine ⟨((b,b),a),L.toContinuousLinearMap,
    (h.low E F hi hn hk hα'.le).admissible hn,?_,?_,?_⟩
  · intro w p
    change F.read (L w) p = linearized k q (F.read b) (F.read b) (E.read a) (E.read w) p
    rw [hL,linearized,linearized,hb _ (norm_sphere_point p)]
  · exact fun w p => (hL w p).trans
      (linearized_initial E hk0 hk q hα'.le (E.ray (by decide) a) ha w p)
  exact LinearMap.index_of_bijective (f:=L.toContinuousLinearMap.toLinearMap) L.bijective

/-- Injectivity follows from the maximum principle. Fredholmness and the
index calculation use only admissible triples and the round endpoint. -/
theorem HighSolves.invertible (h : HighSolves E F k q d u)
    (hi : ∀ w, value (i w) = E.inc w) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (hR : ContDiffAt ℝ ∞ R (d,u))
    (he : ResidualAt E F k q i hα'.le R (d,u)) :
    ((fderiv ℝ R (d,u)) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
  have hn := hk0.trans_le hk
  have ha := (h.low E F hi hn hk hα'.le).admissible hn
  have hl := he.linearizes E F hi hk hα hα'.le ha (hR.differentiableAt (by simp))
  have hinj := Linearizes.injective E F hl hk0 hk hq hα hα'.le h.1 h.2.1
    (F.regular _) (F.regular _) (E.regular _) (E.ray (by decide) _) h.2.2
  have hf := admissible_fredholm E F hi hk0 hk hα hα' ha hl
  obtain ⟨z₀,L₀,ha₀,hL₀,_,hidx⟩ := initial_index E F hi hk0 hk hq hα hα'
  have hind := (admissible_index E F hi hk0 hk hα hα' ha₀ ha hL₀ hl).trans hidx
  exact hf.isInvertible_of_injective_of_index_eq_zero hinj hind

end PrescribedLp.Spherical
