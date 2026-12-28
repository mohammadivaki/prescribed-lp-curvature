import PrescribedLp.GuanBarrier
import PrescribedLp.GuanApprox

/-! # The limit as p decreases to one -/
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


namespace Guan

theorem small_exponents (hD : 0 < D) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ j, 0 < c j ∧ c j < 1 ∧ c j * D ≤ 1 := by
  let c (j : ℕ) := (1 / ((j:ℝ)+1))/(D+2)
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.div_const (D+2)
  rw [zero_div] at ht
  refine ⟨c,ht,fun j => ?_⟩
  have hb : 1 / ((j:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h : 0 < c j := by unfold c; positivity
  have h' : c j * (D+2) ≤ 1 := by unfold c; rwa [div_mul_cancel₀ _ (by positivity)]
  exact ⟨h,by nlinarith,by linarith⟩

theorem datum_tendsto {G W : ℕ → Ambient n → ℝ} {c : ℕ → ℝ}
    (ht : Tendsto c atTop (𝓝 0)) (hc : ∀ i, 0 < c i)
    (hG : ∀ i, Positive (G i)) (h : Pointwise G g) (hw : ∀ i, SphereBound 2 (W i) D) :
    Pointwise (fun i => datum (c i) (W i) (G i) 1) g := by
  intro x hx
  have hl := ht.mul_const D
  rw [zero_mul] at hl
  have he : Tendsto (fun i => c i * W i x) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => dist_nonneg) (fun i => ?_)
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (hc i)]
    exact mul_le_mul_of_nonneg_left ((hw i).val hx) (hc i).le
  have hl' := he.rexp.mul (h x hx)
  rw [Real.exp_zero,one_mul] at hl'
  apply hl'.congr'
  exact Eventually.of_forall fun i => by
    change Real.exp (c i * W i x) * G i x = datum (c i) (W i) (G i) 1 x
    rw [datum_eq (hG i) (right_mem_Icc.mpr zero_le_one) hx,blend_one]

end Guan

/-- Existence in the support function formulation of the theorem on p. 2.
The exponent in the auxiliary equation is one throughout the limit passage. -/
theorem guan_support (hk0 : 0 < k) (hk : k < n)
    (hg : Positive g) (he : SymmetricData g) (hd : ClassOn 1 1 g) :
    ∃ (s : Ambient n → ℝ) (γ : ℝ≥0),
      0 < γ ∧ γ < 1 ∧ ClassOn 2 γ s ∧ SymmetricData s ∧ Auxiliary k 1 s g s := by
  obtain ⟨a,M,G,ha,hM,hG,hGe,hGd,hGt⟩ := guan_approx hg he hd
  obtain ⟨D,b,B,A,hD,hb,hB,hA,hs⟩ := Guan.branch hk0 hk ha hM
  obtain ⟨c,ht,hc⟩ := Guan.small_exponents hD
  choose S W hw hs' he' hf hS hu hE using fun j =>
    hs _ (hG j) (hGe j) (hGd j) (c j) (hc j).1 (hc j).2.1 (hc j).2.2
  have hlim := Guan.datum_tendsto ht (fun i => (hc i).1) (fun i => (hG i).positive ha) hGt hw
  obtain ⟨s,φ,γ,hφ,hγ,hγ',hr,hl,hsol⟩ := auxiliary_selection hk0 hk.le
    (lt_min (one_div_pos.mpr hA) hb)
    (lt_of_lt_of_le (by positivity : 0 < 2*A) (le_max_left _ (2*B))) hA
    (fun j => (hS j).field.enlarge (min_le_left _ _) (le_max_left _ _))
    (fun j => (hf j).field.enlarge (min_le_right _ _) (le_max_right _ _)) hs' hu hE
  have hp : Positive s := fun x hx => (one_div_pos.mpr hA).trans_le
    (ge_of_tendsto (hl x hx) (Eventually.of_forall fun i => (hS (φ i)).lower_bound x hx))
  refine ⟨s,γ,hγ,hγ',hr,?_,hsol s g hp hl
    (fun x hx => (hlim x hx).comp hφ.tendsto_atTop)⟩
  intro x hx
  exact tendsto_nhds_unique (hl (-x) (by rwa [norm_neg]))
    ((hl x hx).congr' (Eventually.of_forall fun i => (he' (φ i) x hx).symm))

end PrescribedLp
