import PrescribedLp.UniformBounds
import PrescribedLp.RadialHolder

/-! # The two-jet norm is bounded by the spherical C³ norm -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

open PrescribedLp.Uniform
variable {M : ℝ} {s : Ambient n → ℝ}

theorem sphere_difference (hα : α ≤ 1) (hM : 0 ≤ M)
    (hv : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ M)
    (hd : ∀ y ∈ outer n, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ 8*M)
    (p q : RoundSphere n) : ‖f p - f q‖ ≤ 8*M * dist p q ^ (α:ℝ) := by
  rcases le_total (dist p q) (1/4) with he|he
  · have h := (convex_ball (q:Ambient n) (2 * (1/4))).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z (ball_outer q hz)).1) (fun z hz => (hd z (ball_outer q hz)).2)
      (mem_ball_self (by norm_num)) (lt_of_le_of_lt he (by norm_num : (1:ℝ)/4 < 2*(1/4)))
    rw [← dist_eq_norm (p:Ambient n)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_small hα dist_nonneg (he.trans (by norm_num))) (by positivity))
  · have h₀ : 1/4 ≤ dist p q ^ (α:ℝ) := by
      rcases le_total (dist p q) 1 with hh|hh
      · exact he.trans (rpow_small hα dist_nonneg hh)
      · exact le_trans (by norm_num) (Real.one_le_rpow hh α.coe_nonneg)
    apply (norm_sub_le _ _).trans
    nlinarith only [hv _ (norm_sphere_point p),hv _ (norm_sphere_point q),
      mul_le_mul_of_nonneg_left h₀ hM]

theorem near_iterated (h : SphereBound 3 s M) (hx : x ∈ outer n)
    (hm : m ≤ 3) : ‖iteratedFDeriv ℝ m s x‖ ≤ 8*M := by
  have hn := outer_ne hx
  have hp := norm_pos_iff.mpr hn
  have he := h.scale.norm (h.lower hm).smooth (point_ne (point x hn)) hp
  rw [point_mul,add_zero] at he
  rw [he]
  refine mul_le_mul ?_ (h.bound m hm _ (norm_sphere_point _)) (norm_nonneg _) (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) (inv_norm_le hx) m).trans
    ((pow_le_pow_right₀ (by norm_num) hm).trans (by norm_num))

theorem jet_norm_of_sphereBound (hα : α ≤ 1) (hM : 0 ≤ M) {u : C2 n α}
    (h : SphereBound 3 (lift u) M) : ‖u‖ ≤ 9*M := by
  let s := lift u
  have hv (x : Ambient n) (hx : ‖x‖ = 1) : ‖s x‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact h.val hx
  have hg (x : Ambient n) (hx : ‖x‖ = 1) : ‖fderiv ℝ s x‖ ≤ M :=
    ((h.lower (by norm_num : 2 ≤ 3)).jet hx).first
  have hh (x : Ambient n) (hx : ‖x‖ = 1) : ‖fderiv ℝ (fderiv ℝ s) x‖ ≤ M :=
    ((h.lower (by norm_num : 2 ≤ 3)).jet hx).second
  have hr (x : Ambient n) (hx : x ∈ outer n) : ContDiffAt ℝ 3 s x :=
    h.smooth x (outer_ne hx)
  have he (x : Ambient n) (hx : x ∈ outer n) :
      ContDiffAt ℝ 2 (fderiv ℝ s) x := (hr _ hx).fderiv_right le_rfl
  have h₀ := sphere_difference hα hM hv (fun x hx =>
    ⟨(hr x hx).differentiableAt (by norm_num),by
      rw [← norm_iteratedFDeriv_one (𝕜:=ℝ)]
      exact near_iterated h hx (by norm_num)⟩)
  have h₁ := sphere_difference hα hM hg (fun x hx =>
    ⟨(he x hx).differentiableAt two_ne_zero,by
      rw [← norm_iteratedFDeriv_one (𝕜:=ℝ),norm_iteratedFDeriv_fderiv]
      exact near_iterated h hx (by norm_num)⟩)
  have h₂ := sphere_difference hα hM hh (fun x hx =>
    ⟨((he x hx).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero,by
      rw [← norm_iteratedFDeriv_one (𝕜:=ℝ),norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact near_iterated h hx (by norm_num)⟩)
  change ‖u.val‖ ≤ 9*M
  have hv' (p : RoundSphere n) : ‖u.val p‖ ≤ M := by
    rw [jet_at,Prod.norm_def,Prod.norm_def]
    exact max_le (hv _ (norm_sphere_point p))
      (max_le (hg _ (norm_sphere_point p)) (hh _ (norm_sphere_point p)))
  apply (HolderSpace.norm_le_of_norm_le_of_norm_sub_le hM
    (by positivity : 0 ≤ 8*M) hv' ?_).trans_eq (by ring)
  intro p q
  rw [jet_at,jet_at,Prod.norm_def,Prod.snd_sub,Prod.norm_def]
  exact max_le (h₀ p q) (max_le (h₁ p q) (h₂ p q))

end PrescribedLp.Spherical
