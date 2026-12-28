import PrescribedLp.GuanEstTrace
import PrescribedLp.UniformRoot

/-! # The uniform C² bound at p = 1 -/

open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open ChouWang PrescribedLp.Gradient EK Spherical Trace PrescribedLp.Uniform
variable {n k : ℕ} {a M L A : ℝ} {b s : Ambient n → ℝ} {x y : Ambient n}
set_option maxHeartbeats 650000

theorem AuxiliaryEstimates.enlarge (h : AuxiliaryEstimates s s L)
    (hL : 0 < L) (hle : L ≤ A) : AuxiliaryEstimates s s A := by
  have hi := one_div_le_one_div_of_le hL hle
  intro x hx
  obtain ⟨hl,hu,hd⟩ := h x hx
  refine ⟨hi.trans hl,hu.trans hle,fun u hv ho => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd u hv ho
  exact ⟨h₁.trans hle,h₂.trans hle,hi.trans h₃,h₄.trans hle⟩

theorem guan_auxiliary_bounds (hk0 : 0 < k) (hk : k ≤ n) (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ b s : Ambient n → ℝ, Field b a M → Smooth 4 s →
      SymmetricData s → Auxiliary k 1 s b s → AuxiliaryEstimates s s B := by
  have hn := hk0.trans_le hk
  let L : ℝ := 2*n*M
  have hL : 0 < L := by unfold L; positivity
  let c := a^n / L^(n-1)
  have hc : 0 < c := by unfold c; positivity
  let B := 3*L + 1/c
  have hB : 0 < B := by unfold B; positivity
  have hu : L + L + L ≤ B := by unfold B; linarith [one_div_pos.mpr hc]
  have hl : 1/B ≤ c := by
    apply (div_le_iff₀ hB).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (by unfold B; linarith)
  refine ⟨B,hB,fun b s hb hs he h => ?_⟩
  have ht := h.trace_at_one hk0 hk hb hs
  have hτ := h.radii_at_one hk0 hk ha hb ht
  have hval (x) (hx : ‖x‖ = 1) : s x ∈ Icc c L :=
    support_between_radii hn h.1 he hτ hx
  intro x hx
  obtain ⟨hlx,hux⟩ := hval x hx
  have hu' : L ≤ B := by linarith only [hu,hL]
  refine ⟨hl.trans hlx,hux.trans hu',fun u hv ho => ?_⟩
  have hg := h.first_from_trace hn (hs.lower (by norm_num)) hL.le hval hc
    (fun y hy => (hval y hy).2) hL ht hx hv ho
  obtain ⟨hmin,hmax⟩ := hτ x hx u hv ho
  refine ⟨hg.trans hu,?_,hl.trans hmin,hmax.trans hu'⟩
  change c ≤ second s x u + s x at hmin
  change second s x u + s x ≤ L at hmax
  exact abs_le.mpr ⟨by linarith only [hmin,hux,hc,hu'],
    by linarith only [hmax,hlx,hc,hu']⟩

/-- For the equation F(τ[s]) = b, the trace estimate and evenness control
the C² norm, the reciprocal of s and the reciprocals of the principal radii. -/
theorem guan_estimate (hk0 : 0 < k) (hk : k ≤ n) (ha : 0 < a) (hM : 0 < M) :
    ∃ A, 0 < A ∧ ∀ b s : Ambient n → ℝ, Uniform.Datum 2 b a M → Spherical.Ray s →
      EK.Smooth 4 s → SymmetricData s → Auxiliary k 1 s b s →
      Uniform.Datum 2 s (1/A) A ∧ AuxiliaryEstimates s s A := by
  obtain ⟨B,hB,hest⟩ := guan_auxiliary_bounds hk0 hk ha (by positivity : 0 < 2*M)
  obtain ⟨C,_,hb⟩ := Uniform.radial_bound n hB
  refine ⟨max B C,hB.trans_le (le_max_left _ _),fun b s hd hr hs he h => ?_⟩
  have h₀ := hest b s hd.field hs he h
  have h₁ := h₀.enlarge hB (le_max_left B C)
  have h₂ := hb _ hr (field_auxiliary hB h₀ (hs.lower (by norm_num))).toBounds
  exact ⟨⟨⟨h₂.scale,h₂.smooth,fun i hi x hx => (h₂.bound i hi x hx).trans (le_max_right _ _)⟩,
    fun x hx => (h₁ x hx).1⟩,h₁⟩

end PrescribedLp
