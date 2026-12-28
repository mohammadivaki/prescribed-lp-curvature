import PrescribedLp.Compactness
import PrescribedLp.Closedness
import PrescribedLp.Approximation
import PrescribedLp.EKHolder
import PrescribedLp.GradientHolder

/-! # Compactness on a fixed annulus -/

open Metric Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp

open PrescribedLp.Gradient Trace EK

variable {n : ℕ} {S : ℕ → Ambient n → ℝ} {M C γ : ℝ}

/-- The uniform norm bound on the datum used in Proposition 2.3. -/
abbrev DataRange (f : Ambient n → ℝ) (m M : ℝ) := Approximation.DataBounds f m M

theorem controlled_by_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → Ambient n → Y} {B : ℝ}
    (h : ∀ i x, x ∈ band n → ‖F i x‖ ≤ B)
    (hd : ∀ i x, x ∈ band n → DifferentiableAt ℝ (F i) x)
    (hb : ∀ i x, x ∈ band n → ‖fderiv ℝ (F i) x‖ ≤ M) :
    Controlled (shell n) F := by
  refine ⟨fun x => Metric.equicontinuousAt_iff_right.mpr ?_,
    B,fun i y hy => h i _ (shell_sub n hy)⟩
  intro ε hε
  have hc : ContinuousAt (fun y : shell n => M * dist y x) x := by fun_prop
  have h0 : M * dist x x < ε := by simpa
  filter_upwards [hc.eventually (gt_mem_nhds h0),
    ball_mem_nhds x (by norm_num : (0:ℝ) < 1/4)] with y hy hy'
  intro i
  rw [dist_comm,dist_eq_norm]
  have hu := ball_sub_band x.prop
  have he := (convex_ball (x:Ambient n) (1/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd i z (hu hz)) (fun z hz => hb i z (hu hz))
    (mem_ball_self (by norm_num)) (show (y:Ambient n) ∈ ball (x:Ambient n) (1/4) from hy')
  apply he.trans_lt
  rwa [← dist_eq_norm]

theorem controlled_by_holder {E Y : Type} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    {F : ℕ → E → Y} {K : Set E} (hγ : 0 < γ)
    (h : ∀ i x, x ∈ K → ‖F i x‖ ≤ M)
    (hh : ∀ i, ∀ x ∈ K, ∀ y ∈ K, ‖F i y - F i x‖ ≤ C * dist y x ^ γ) :
    Controlled K F := by
  refine ⟨fun x => Metric.equicontinuousAt_iff_right.mpr ?_,M,h⟩
  intro ε hε
  have hc : ContinuousAt (fun y : K => C * dist y x ^ γ) x :=
    continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (Or.inr hγ.le))
  have h0 : C * dist x x ^ γ < ε := by simpa [Real.zero_rpow hγ.ne']
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with y hy
  intro i
  rw [dist_comm,dist_eq_norm]
  exact (hh i x x.prop y y.prop).trans_lt hy

theorem holder_at_two {s : Ambient n → ℝ} {x : Ambient n} (hx : x ∈ inside n)
    (hc : ContDiffAt ℝ 2 s x) (hC : 0 ≤ C)
    (hh : ∀ y ∈ inside n, ∀ z ∈ inside n,
      ‖fderiv ℝ (fderiv ℝ s) y - fderiv ℝ (fderiv ℝ s) z‖ ≤ C * dist y z ^ γ) :
    HolderRegularAt 2 γ s x := by
  have h₁ := hc.fderiv_right (m:=1) le_rfl
  have h₂ := h₁.fderiv_right (m:=0) le_rfl
  refine HolderRegularAt.of_deriv (m:=1) hc (HolderRegularAt.of_deriv (m:=0) h₁
    ⟨h₂,C,hC,inside n,(inside_open n).mem_nhds hx,fun y hy z hz => ?_⟩)
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
    dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hh y hy z hz

private theorem tendsto_sub_norm {E : Type} [NormedAddCommGroup E]
    {u : ℕ → E} {a : E} (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun j => ‖u j - a‖) atTop (𝓝 0) := by
  simpa only [sub_self,norm_zero] using (h.sub (tendsto_const_nhds (x:=a))).norm

/-- Selection preserves the full exponent on every smaller annulus. -/
theorem annulus_selection_uniform (hC : 0 ≤ C) (hγ : 0 < γ)
    (hs : ∀ j, Bounds (S j) M)
    (hh : ∀ j, ∀ x ∈ shell n, ∀ y ∈ shell n,
      ‖fderiv ℝ (fderiv ℝ (extend (S j))) y - fderiv ℝ (fderiv ℝ (extend (S j))) x‖ ≤
        C * dist y x ^ γ) :
    ∃ (s : Ambient n → ℝ) (w : ℕ → ℕ), StrictMono w ∧
      (∀ x ∈ inside n, HolderRegularAt 2 γ s x) ∧
      TendstoUniformlyOn ((extend ∘ S) ∘ w) s atTop (inside n) ∧
      TendstoUniformlyOn (D ((extend ∘ S) ∘ w)) (fderiv ℝ s) atTop (inside n) ∧
      TendstoUniformlyOn (D (D ((extend ∘ S) ∘ w))) (fderiv ℝ (fderiv ℝ s)) atTop (inside n) := by
  let G := extend ∘ S
  have hb (j x) (hx : x ∈ band n) : JetBound (G j) x (8*M) := (hs j).jet hx
  have hd (j x) (hx : x ∈ band n) : ContDiffAt ℝ 2 (G j) x := (hb j x hx).smooth
  have hval (j x) (hx : x ∈ band n) : ‖G j x‖ ≤ 3*M := by
    change ‖‖x‖ * S j (Isotropic.normal x)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_norm,Real.norm_eq_abs]
    exact mul_le_mul hx.2 ((hs j).val _ (Isotropic.normal_norm (band_ne hx)))
      (abs_nonneg _) (by norm_num)
  have hc := controlled_by_deriv hval
    (fun j x hx => (hd j x hx).differentiableAt two_ne_zero) (fun j x hx => (hb j x hx).first)
  have hc' : Controlled (shell n) (D G) := controlled_by_deriv
    (fun j x hx => (hb j x hx).first)
    (fun j x hx => ((hd j x hx).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero)
    (fun j x hx => (hb j x hx).second)
  have hc'' : Controlled (shell n) (D (D G)) := controlled_by_holder hγ
    (fun j x hx => (hb j x (shell_sub n hx)).second) hh
  obtain ⟨s,w,hw,hg,h₀,h₁,h₂⟩ :=
    c2_subsequence (shell_compact n) (inside_open n) (inside_sub n)
      (fun j x hx => hd j x (shell_sub n (inside_sub n hx))) hc hc' hc''
  refine ⟨s,w,hw,fun x hx => holder_at_two hx (hg.contDiffAt
    ((inside_open n).mem_nhds hx)) hC ?_,h₀,h₁,h₂⟩
  · intro y hy z hz
    exact le_of_tendsto (((h₂.tendsto_at hy).sub (h₂.tendsto_at hz)).norm)
      (Eventually.of_forall fun j => hh (w j) z (inside_sub n hz) y (inside_sub n hy))

theorem annulus_selection (hC : 0 ≤ C) (hγ : 0 < γ)
    (hs : ∀ j, Bounds (S j) M)
    (hh : ∀ j, ∀ x ∈ shell n, ∀ y ∈ shell n,
      ‖fderiv ℝ (fderiv ℝ (extend (S j))) y - fderiv ℝ (fderiv ℝ (extend (S j))) x‖ ≤
        C * dist y x ^ γ) :
    ∃ (s : Ambient n → ℝ) (w : ℕ → ℕ), StrictMono w ∧
      (∀ x ∈ inside n, HolderRegularAt 2 γ s x) ∧ JetLimit ((extend ∘ S) ∘ w) s := by
  obtain ⟨s,w,hw,hg,h₀,h₁,h₂⟩ := annulus_selection_uniform hC hγ hs hh
  refine ⟨s,w,hw,hg,fun x hx => ?_⟩
  have hin := mem_inside hx
  exact ⟨h₀.tendsto_at hin,h₁.tendsto_at hin,tendsto_sub_norm (h₂.tendsto_at hin)⟩

end PrescribedLp
