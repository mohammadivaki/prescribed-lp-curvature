import PrescribedLp.EKApplications
import PrescribedLp.JetConstructor

/-! # Auxiliary estimates with a bound on the ambient derivatives -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Uniform
open PrescribedLp.Gradient EK Spherical Trace
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

structure RawField (f : Ambient n → ℝ) (a M : ℝ) : Prop where
  lower : ∀ x, ‖x‖ = 1 → a ≤ f x
  val : ∀ x, ‖x‖ = 1 → |f x| ≤ M
  jet : ∀ {x}, ‖x‖ = 1 → JetBound f x M

theorem RawField.positive (h : RawField f a M) (ha : 0 < a) : Positive f :=
  fun _ hx => ha.trans_le (h.lower _ hx)

theorem RawField.range (h : RawField f a M) (x : Ambient n) (hx : ‖x‖ = 1) :
    f x ∈ Icc a M := ⟨h.lower x hx,(le_abs_self _).trans (h.val _ hx)⟩

theorem RawField.field (h : RawField f a M) : Field f a (2*M) := by
  have hm (x : Ambient n) (hx : ‖x‖ = 1) : M ≤ 2*M := by linarith [(h.jet hx).nonneg]
  refine ⟨⟨fun _ hx => (h.jet hx).smooth,fun x hx => (h.val x hx).trans (hm x hx),
    fun x hx => (sphericalGradient_le _ hx).trans ((h.jet hx).first.trans (hm x hx)),?_⟩,h.lower⟩
  intro x hx y hy _
  have hj := h.jet hx
  rw [Trace.second,arc_second hj.smooth,dir_pair hj.smooth,dir,two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact hj.second_unit hy hy
  · simpa only [Real.norm_eq_abs,hx,mul_one] using (fderiv ℝ f x).le_of_opNorm_le hj.first x

theorem ratio_estimate (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 ≤ B ∧ ∀ v g : Ambient n → ℝ, RawField v a M → RawField g a M →
      DataBound (fun x => g x / v x) B := by
  let L (z : ℝ × ℝ) := z.2 / z.1
  let U := Icc a M ×ˢ Icc a M
  have hc : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hd : ∀ z ∈ U, ContDiffAt ℝ 2 L z :=
    fun z hz => contDiffAt_snd.div contDiffAt_fst (ha.trans_le hz.1.1).ne'
  obtain ⟨C,hC,hc'⟩ := JetBound.on_compact hc hd
  let R := C*M+C*M*M
  have hR : 0 ≤ R := by unfold R; positivity
  have hp := div_pos ha hM
  refine ⟨(2*R)/(a/M),by positivity,fun v g hv hg x hx y hy _ => ?_⟩
  let b := fun u => g u / v u
  have hb : a/M ≤ b x := div_le_div₀ (hg.positive ha x hx).le (hg.lower x hx) (hv.positive ha x hx)
    (hv.range x hx).2
  have hj : JetBound b x R := (hc' _ ⟨hv.range _ hx,hg.range _ hx⟩).comp
    (f:=fun u => (v u,g u)) ((hv.jet hx).prod (hg.jet hx))
  have hfirst (z : Ambient n) (hz : ‖z‖ = 1) : |fderiv ℝ b x z| ≤ R := by
    simpa only [Real.norm_eq_abs,hz,mul_one] using (fderiv ℝ b x).le_of_opNorm_le hj.first z
  have hq (u : ℝ) (hu : |u| ≤ 2*R) : |u / b x| ≤ 2*R / (a/M) := by
    rw [abs_div,abs_of_pos (hp.trans_le hb)]
    exact div_le_div₀ (by positivity) hu hp hb
  change |Trace.first b x y / b x| ≤ _ ∧ _ ≤ Trace.second b x y / b x
  constructor
  · apply hq
    rw [Trace.first,(along_arc (hj.smooth.differentiableAt two_ne_zero) y).deriv]
    exact (hfirst _ hy).trans (by linarith)
  · apply neg_le.mp
    refine (neg_le_abs _).trans (hq _ ?_)
    rw [Trace.second,arc_second hj.smooth,dir_pair hj.smooth,dir,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hj.second_unit hy hy) (hfirst _ hx))

theorem raw_uniform_auxiliary (n : ℕ)
    (ha : 0 < a) (hM : 0 < M) :
    ∃ A, 0 < A ∧ ∀ k, 0 < k → k ≤ n → ∀ q : ℝ, 1 < q → ∀ v g s : Ambient n → ℝ, RawField v a M → RawField g a M →
      Smooth 4 s → Auxiliary k q v g s → AuxiliaryEstimates v s A := by
  obtain ⟨C,hC,hc⟩ := ratio_estimate (n:=n) ha hM
  obtain ⟨A,hA,hest⟩ := auxiliary_uniform n ha hM ha hM hC (2*M)
  refine ⟨A,hA,fun k hk0 hk q hq v g s hv hg =>
    hest k hk0 hk q hq _ _ _ hv.range hg.range hv.field.smooth hg.field.smooth
    (hc v g hv hg) ?_⟩
  exact fun x hx y hy ho => (le_abs_self _).trans (hv.field.hess x hx y hy ho)


end PrescribedLp.Uniform
