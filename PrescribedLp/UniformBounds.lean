import PrescribedLp.UniformRadial
import PrescribedLp.RawField

/-! # Comparison of the C² estimates with the radial norm -/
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

theorem SphereBound.jet (h : SphereBound 2 f M) {x : Ambient n} (hx : ‖x‖ = 1) :
    JetBound f x M := by
  refine ⟨h.smooth x (by intro h; simp [h] at hx),?_,?_⟩
  · simpa only [norm_iteratedFDeriv_one] using h.bound 1 (by norm_num) x hx
  · rw [← norm_iteratedFDeriv_one (𝕜:=ℝ),norm_iteratedFDeriv_fderiv]
    exact h.bound 2 le_rfl _ hx

theorem SphereBound.val (h : SphereBound r f M) {x : Ambient n} (hx : ‖x‖ = 1) :
    |f x| ≤ M := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h.bound 0 (Nat.zero_le _) x hx

theorem SphereBound.raw (h : SphereBound 2 f M) (hl : ∀ x, ‖x‖ = 1 → a ≤ f x) :
    RawField f a M := ⟨hl,fun _ hx => h.val hx,fun {_} hx => h.jet hx⟩

theorem SphereBound.field (h : SphereBound 2 f M) (hl : ∀ x, ‖x‖ = 1 → a ≤ f x) :
    Field f a (2*M) := (h.raw hl).field

theorem field_range (h : Field f a b) : DataRange f a b := fun _ hx =>
  ⟨h.lower _ hx,(le_abs_self _).trans (h.val _ hx),h.grad _ hx,h.hess _ hx⟩

theorem bound_of_jet (h : Ray s) (hv : ∀ x, ‖x‖ = 1 → |s x| ≤ M)
    (hj : ∀ x, ‖x‖ = 1 → JetBound s x M) : SphereBound 2 s M := by
  refine ⟨fun a ha y _ => by rw [h.scale a ha,pow_zero,one_smul],h.smooth,?_⟩
  intro i hi x hx
  interval_cases i
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hv x hx
  · rw [norm_iteratedFDeriv_one]
    exact (hj x hx).first
  · rw [show 2 = 1+1 from rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    exact (hj x hx).second

theorem normalized_jet_bound (n : ℕ) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ s : Ambient n → ℝ, Bounds s M →
      ∀ x, ‖x‖ = 1 → JetBound (s ∘ NormedSpace.normalize) x B := by
  let F (z : Ambient n × ℝ) := z.2 / ‖z.1‖
  let W := sphere (0:Ambient n) 1 ×ˢ Icc (-M) M
  have hc : IsCompact W := (isCompact_sphere _ _).prod isCompact_Icc
  have hd : ∀ z ∈ W, ContDiffAt ℝ 2 F z := by
    intro z hz
    have hn : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
    have hne := hn.trans_ne one_ne_zero
    exact contDiffAt_snd.div (contDiffAt_fst.norm ℝ (norm_ne_zero_iff.mp hne)) hne
  obtain ⟨B,hB,hJ⟩ := JetBound.on_compact hc hd
  let L := max 1 (8*M)
  refine ⟨max M (B*L+B*L*L),hM.trans_le (le_max_left _ _),fun s hb => ?_⟩
  intro x hx
  have he : x ∈ band n := by simp [band,hx]; norm_num
  have hj := (JetBound.identity x (le_max_left 1 (8*M))).prod
    ((hb.jet he).mono (le_max_right 1 _))
  have hm : (id x,extend s x) ∈ W := by
    refine ⟨mem_sphere_zero_iff_norm.mpr hx,?_⟩
    rw [extend_eq _ hx]
    exact abs_le.mp (hb.val x hx)
  have hc' := ((hJ _ hm).comp (f:=fun y => (id y,extend s y)) hj).mono (le_max_right M _)
  have hu : s ∘ NormedSpace.normalize =ᶠ[𝓝 x] F ∘ (fun y => (id y,extend s y)) := by
    filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
    change s (‖y‖⁻¹ • y) = ‖y‖ * s (‖y‖⁻¹ • y) / ‖y‖
    rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hy)]
  exact ⟨hc'.smooth.congr_of_eventuallyEq hu,by rw [hu.fderiv_eq]; exact hc'.first,
    by rw [hu.fderiv.fderiv_eq]; exact hc'.second⟩

theorem radial_bound (n : ℕ) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ s : Ambient n → ℝ, Ray s → Bounds s M → SphereBound 2 s B := by
  obtain ⟨B,hB,h⟩ := normalized_jet_bound n hM
  refine ⟨max M B,hM.trans_le (le_max_left _ _),fun s hr hb =>
    bound_of_jet hr (fun x hx => (hb.val x hx).trans (le_max_left _ _)) ?_⟩
  intro x hx
  have he : s =ᶠ[𝓝 x] s ∘ NormedSpace.normalize := by
    filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
    exact (hr.scale _ (inv_pos.mpr (norm_pos_iff.mpr hy)) y).symm
  have hj := (h s hb x hx).mono (le_max_right M B)
  exact ⟨hj.smooth.congr_of_eventuallyEq he,by rw [he.fderiv_eq]; exact hj.first,
    by rw [he.fderiv.fderiv_eq]; exact hj.second⟩

end PrescribedLp.Uniform
