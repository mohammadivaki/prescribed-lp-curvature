import PrescribedLp.UniformHigher
import PrescribedLp.AuxiliaryTheorem

/-! # The uniform Hölder bound for individual solutions -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}
open EK Trace
open scoped RealInnerProductSpace
variable {f s : Ambient n → ℝ} {a b A : ℝ} {r : ℕ}

theorem eval_norm {F : ContinuousMultilinearMap ℝ (fun _ : Fin m => Ambient n) (Seq ℝ)} (t : K) :
    ‖(ContinuousMap.evalCLM ℝ (M:=ℝ) t).compContinuousMultilinearMap F‖ ≤ ‖F‖ := by
  exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg F)
    fun z => ((F z).norm_coe_le_norm t).trans (F.le_opNorm z)

theorem eval_bound (hv : ClassOn m δ V) (hb : HolderBound m δ V M) (t : K)
    (he : ∀ x : Ambient n, ‖x‖ = 1 → f =ᶠ[𝓝 x] slice V t) : HolderBound m δ f M := by
  have hd (i : ℕ) (hi : i ≤ m) (x : Ambient n) (hx : ‖x‖ = 1) :
      iteratedFDeriv ℝ i f x =
        (ContinuousMap.evalCLM ℝ (M:=ℝ) t).compContinuousMultilinearMap (iteratedFDeriv ℝ i V x) :=
    ((he x hx).iteratedFDeriv ℝ i).eq_of_nhds.trans
      ((ContinuousMap.evalCLM ℝ (M:=ℝ) t).iteratedFDeriv_comp_left (hv x hx).cont (by exact_mod_cast hi))
  constructor
  · intro j hj x hx
    rw [hd j hj _ hx]
    exact (eval_norm t).trans (hb.1 j hj _ hx)
  intro x hx y hy
  rw [hd m le_rfl _ hx,hd m le_rfl _ hy,dist_eq_norm]
  have hh := hb.2 x hx y hy
  rw [dist_eq_norm] at hh
  have heq : (ContinuousMap.evalCLM ℝ (M:=ℝ) t).compContinuousMultilinearMap (iteratedFDeriv ℝ m V x)
      - (ContinuousMap.evalCLM ℝ (M:=ℝ) t).compContinuousMultilinearMap (iteratedFDeriv ℝ m V y) =
      (ContinuousMap.evalCLM ℝ (M:=ℝ) t).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m V x - iteratedFDeriv ℝ m V y) := by
    ext z
    rfl
  rw [heq]
  exact (eval_norm t).trans hh

theorem Family.bounds (h : Family k q V G S) (hc : ClassOn r δ (bundle S)) (hδ : 0 < δ) :
    ∃ B, 0 < B ∧ ∀ j, HolderBound r δ (S j) B := by
  obtain ⟨B,hB,hb⟩ := hc.bound hδ
  obtain ⟨A,_,ha⟩ := h.radial
  refine ⟨B,hB,fun j => eval_bound hc hb (idx j) fun x hx => ?_⟩
  exact (SphereBound.near hx ha).values.mono fun y hy => (hy j).symm

theorem uniform_of_sequences {X : Type} {P : X → Prop} {B : X → ℝ → Prop}
    (mono : ∀ x, ∀ b c, b ≤ c → B x b → B x c)
    (h : ∀ u : ℕ → X, (∀ j, P (u j)) → ∃ b, 0 < b ∧ ∀ j, B (u j) b) :
    ∃ b, 0 < b ∧ ∀ x, P x → B x b := by
  by_contra! hbad
  choose u hu hfail using fun j : ℕ => hbad ((j:ℝ)+1) (by positivity)
  obtain ⟨b,_,hB⟩ := h u hu
  obtain ⟨j,hj⟩ := exists_nat_gt b
  exact hfail j (mono _ b _ (hj.le.trans (le_add_of_nonneg_right zero_le_one)) (hB j))

theorem bound_mono (h : HolderBound r δ s a) (hle : a ≤ b) : HolderBound r δ s b :=
  ⟨fun i hi x hx => (h.1 i hi x hx).trans hle,fun x hx y hy => (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _))⟩

end PrescribedLp.Uniform
