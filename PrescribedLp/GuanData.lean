import PrescribedLp.CompositionBounds

/-! # The right hand side for exponents close to one -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical PrescribedLp.Uniform

variable {n k m : ℕ} {a M N c B D p q t : ℝ} {f s g w : Ambient n → ℝ}
    {α : ℝ≥0} {d : H n α ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 2200


theorem Uniform.SphereBound.plus (hf : SphereBound m f M) (hg : SphereBound m g N) :
    SphereBound m (f + g) (M+N) := by
  refine ⟨fun r hr x hx => ?_,fun x hx => (hf.smooth _ hx).add (hg.smooth _ hx),?_⟩
  · simp only [Pi.add_apply,hf.scale _ hr _ hx,hg.scale _ hr _ hx,smul_add]
  intro i hi x hx
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  rw [iteratedFDeriv_add_apply ((hf.smooth x hn).of_le (by exact_mod_cast hi))
    ((hg.smooth x hn).of_le (by exact_mod_cast hi))]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound i hi x hx) (hg.bound i hi x hx))

theorem Uniform.SphereBound.times (hf : SphereBound m f M) (hc : 0 ≤ c) (h : c*M ≤ N) :
    SphereBound m (c • f) N := by
  refine ⟨fun r hr x hx => ?_,fun x hx => contDiffAt_const.smul (hf.smooth _ hx),?_⟩
  · simp only [Pi.smul_apply,hf.scale _ hr _ hx,pow_zero,one_smul]
  intro i hi x hx
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  rw [iteratedFDeriv_const_smul_apply ((hf.smooth x hn).of_le (by exact_mod_cast hi)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (hf.bound i hi x hx) hc).trans h

theorem Uniform.Datum.blended (hg : Datum 2 g a M) (hM : 0 < M) (ht : t ∈ Icc (0:ℝ) 1) :
    Datum 2 (blend g t) (min a 1) (M+1) := by
  have hc : SphereBound 2 (fun _ : Ambient n => 1) 1 := by
    refine ⟨fun _ _ _ _ => by simp,fun _ _ => contDiffAt_const,?_⟩
    intro i hi x _
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero,norm_one]
    | succ i => simp [iteratedFDeriv_succ_const]
  have h := (hg.toSphereBound.times ht.1 (mul_le_of_le_one_left hM.le ht.2)).plus
    (hc.times (sub_nonneg.mpr ht.2) (by linarith [ht.1] : (1-t)*1 ≤ 1))
  refine ⟨?_,fun x hx => ?_⟩
  · unfold blend
    simpa [Pi.add_def,Pi.smul_def,smul_eq_mul] using h
  · unfold blend
    linarith only [mul_le_mul_of_nonneg_left
      ((min_le_left a 1).trans (hg.lower_bound x hx)) ht.1,
      mul_le_mul_of_nonneg_left (min_le_right a (1:ℝ)) (sub_nonneg.mpr ht.2)]

namespace Guan

def datum (c : ℝ) (w g : Ambient n → ℝ) (t : ℝ) :=
  Real.exp ∘ (c • w + Real.log ∘ blend g t)

theorem datum_bound (n : ℕ) (ha : 0 < a) (hM : 0 < M) :
    ∃ b B, 0 < b ∧ 0 < B ∧ ∀ g w : Ambient n → ℝ, Datum 2 g a M →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ c D : ℝ, 0 ≤ c → c*D ≤ 1 → SphereBound 2 w D →
      Datum 2 (datum c w g t) b B := by
  obtain ⟨N,_,h⟩ := log_bound n 2 (lt_min ha zero_lt_one) (M+1)
  obtain ⟨B,hB,hb⟩ := exp_bound n 2 (1+N)
  exact ⟨_,B,Real.exp_pos _,hB,fun _ _ hg _ ht _ _ hc hD hw =>
    hb _ ((hw.times hc hD).plus (h _ (hg.blended hM ht)))⟩

theorem datum_eq (hg : Positive g) (ht : t ∈ Icc (0:ℝ) 1) {x : Ambient n} (hx : ‖x‖ = 1) :
    datum c w g t x = Real.exp (c * w x) * blend g t x := by
  simp only [datum,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Real.exp_add,Real.exp_log (blend_pos hg ht x hx)]

end Guan

end PrescribedLp
