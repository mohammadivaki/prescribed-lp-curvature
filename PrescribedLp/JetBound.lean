import PrescribedLp.TraceCommute
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Bounds for a smooth function of several fields -/

open Filter Topology
noncomputable section
namespace PrescribedLp

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : E → G} {φ : F → G} {A B : ℝ}

theorem deriv₂_comp (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (φ ∘ f)) x u v =
      fderiv ℝ φ (f x) (fderiv ℝ (fderiv ℝ f) x u v) +
      fderiv ℝ (fderiv ℝ φ) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have he : fderiv ℝ (φ ∘ f) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ φ ∘ f) y ∘L fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp),
      hf.continuousAt.eventually (hφ.eventually (by simp))] with y hy hfy
    exact fderiv_comp _ (hfy.differentiableAt two_ne_zero) (hy.differentiableAt two_ne_zero)
  have hc := (hφ.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero
  have hd := hf.differentiableAt two_ne_zero
  rw [he.fderiv_eq, fderiv_clm_comp (hc.comp x hd)
    ((hf.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero), fderiv_comp x hc hd]
  rfl

theorem deriv₂_apply (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fun y => fderiv ℝ f y v) x u := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero)
    (differentiableAt_const v)]
  simp

theorem deriv₂_prod (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => (f y,g y))) x u v =
      (fderiv ℝ (fderiv ℝ f) x u v, fderiv ℝ (fderiv ℝ g) x u v) := by
  have he : (fun y => fderiv ℝ (fun z => (f z,g z)) y v) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f y v, fderiv ℝ g y v)) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy h'y
    rw [(hy.differentiableAt two_ne_zero).fderiv_prodMk (h'y.differentiableAt two_ne_zero)]
    rfl
  have hd := ((hf.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)
  have hd' := ((hg.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)
  rw [deriv₂_apply (hf.prodMk hg),he.fderiv_eq, hd.fderiv_prodMk hd', deriv₂_apply hf,
    deriv₂_apply hg]
  rfl

structure JetBound (f : E → F) (x : E) (M : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  first : ‖fderiv ℝ f x‖ ≤ M
  second : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M

namespace JetBound

theorem nonneg (h : JetBound f x A) : 0 ≤ A := (norm_nonneg _).trans h.first

theorem mono (h : JetBound f x A) (hle : A ≤ B) :
    JetBound f x B := ⟨h.smooth,h.first.trans hle,h.second.trans hle⟩

theorem const (x : E) (c : F) (h : 0 ≤ A) : JetBound (fun _ => c) x A := by
  refine ⟨contDiffAt_const,?_,?_⟩ <;> simpa using h

theorem identity (x : E) (h : 1 ≤ A) : JetBound id x A := by
  refine ⟨contDiffAt_id,?_,?_⟩
  · rw [fderiv_id]
    exact (ContinuousLinearMap.norm_id_le).trans h
  · rw [show fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from
      funext fun _ => fderiv_id, fderiv_const_apply,norm_zero]
    exact zero_le_one.trans h

theorem second_unit (hf : JetBound f x A) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖fderiv ℝ (fderiv ℝ f) x u v‖ ≤ A := by
  let q := fderiv ℝ (fderiv ℝ f) x
  simpa only [hu,hv,mul_one] using (q u).le_of_opNorm_le (q.le_of_opNorm_le hf.second u) v

theorem prod (hf : JetBound f x A) (hg : JetBound g x A) :
    JetBound (fun y => (f y,g y)) x A := by
  refine ⟨hf.smooth.prodMk hg.smooth,?_,?_⟩
  · rw [(hf.smooth.differentiableAt two_ne_zero).fderiv_prodMk
      (hg.smooth.differentiableAt two_ne_zero),ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le hf.first hg.first
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hf.nonneg fun u hu =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hf.nonneg fun v hv => ?_
    rw [deriv₂_prod hf.smooth hg.smooth, Prod.norm_def]
    exact max_le (hf.second_unit hu hv) (hg.second_unit hu hv)

theorem comp (hφ : JetBound φ (f x) B) (hf : JetBound f x A) :
    JetBound (φ ∘ f) x (B*A + B*A*A) := by
  have ha := hf.nonneg
  have hb := hφ.nonneg
  have hd := hf.smooth.differentiableAt two_ne_zero
  have hc := hφ.smooth.differentiableAt two_ne_zero
  refine ⟨hφ.smooth.comp x hf.smooth,?_,?_⟩
  · rw [fderiv_comp x hc hd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hφ.first hf.first (norm_nonneg _) hb).trans (le_add_of_nonneg_right (by positivity)))
  · have hp : 0 ≤ B*A + B*A*A := by positivity
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hp fun u hu =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hp fun v hv => ?_
    have h₁ (z : E) (hz : ‖z‖ = 1) : ‖fderiv ℝ f x z‖ ≤ A := by
      simpa only [hz,mul_one] using (fderiv ℝ f x).le_of_opNorm_le hf.first z
    have h₂ : ‖fderiv ℝ (fderiv ℝ f) x u v‖ ≤ A := by
      have hh := (fderiv ℝ (fderiv ℝ f) x).le_of_opNorm_le hf.second u
      simpa only [hu,hv,mul_one] using (fderiv ℝ (fderiv ℝ f) x u).le_of_opNorm_le hh v
    rw [deriv₂_comp hf.smooth hφ.smooth]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact ((fderiv ℝ φ (f x)).le_of_opNorm_le hφ.first _).trans
        (mul_le_mul_of_nonneg_left h₂ hb)
    · have hq := (fderiv ℝ (fderiv ℝ φ) (f x)).le_of_opNorm_le hφ.second (fderiv ℝ f x u)
      refine ((fderiv ℝ (fderiv ℝ φ) (f x) (fderiv ℝ f x u)).le_of_opNorm_le hq
        (fderiv ℝ f x v)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ _ hu) hb) (h₁ _ hv)
        (norm_nonneg _) (by positivity)

theorem on_compact {K : Set F} (hK : IsCompact K) (hφ : ∀ z ∈ K, ContDiffAt ℝ 2 φ z) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ K, JetBound φ z B := by
  have hc (z) (hz : z ∈ K) := (hφ z hz).fderiv_right (m:=1) le_rfl
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ φ)
    (fun z hz => (hc z hz).continuousAt.continuousWithinAt)
  obtain ⟨c,hc'⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ φ))
    (fun z hz => ((hc z hz).fderiv_right (m:=0) le_rfl).continuousAt.continuousWithinAt)
  exact ⟨max 0 (max b c),le_max_left _ _,fun z hz => ⟨hφ z hz,
    (hb z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hc' z hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

end JetBound
end PrescribedLp
