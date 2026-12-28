import PrescribedLp.GradientEstimate
import PrescribedLp.Height
import PrescribedLp.TraceProduct
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth approximation of even data on the sphere

Localize a radial extension in an annulus and convolve with an even bump
of integral one. Its first two derivatives are the convolutions of the
corresponding derivatives of the extension.
-/

open Filter Topology Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff Convolution
noncomputable section
namespace PrescribedLp.Approximation

open PrescribedLp.Gradient

variable {n : ℕ} {x : Ambient n} {f : Ambient n → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Ambient n → E}

private def small (n : ℕ) : ContDiffBump (0 : Ambient n) :=
  ⟨1/4,1/2, by norm_num, by norm_num⟩

private def large (n : ℕ) : ContDiffBump (0 : Ambient n) :=
  ⟨2,3,by norm_num,by norm_num⟩

/-- An even compactly supported extension which agrees with f on the unit sphere. -/
def annulus (f : Ambient n → ℝ) (x : Ambient n) :=
  large n x * ((1 - small n x) * f (‖x‖⁻¹ • x))

theorem annulus_eq (f : Ambient n → ℝ) (hx : ‖x‖ = 1) : annulus f x = f x := by
  have h₁ := (small n).zero_of_le_dist (x := x) (by simp [small,hx]; norm_num)
  have h₂ := (large n).one_of_mem_closedBall (x := x) (by simp [large,hx])
  simp [annulus,h₁,h₂,hx]

theorem annulus_near (f : Ambient n → ℝ) (hx : ‖x‖ = 1) :
    annulus f =ᶠ[𝓝 x] f ∘ NormedSpace.normalize := by
  have h₁ : ∀ᶠ y in 𝓝 x, 1/2 < ‖y‖ := continuousAt_id.norm.eventually
    (lt_mem_nhds (by change (1:ℝ)/2 < ‖x‖; rw [hx]; norm_num))
  have h₂ : ∀ᶠ y in 𝓝 x, ‖y‖ < 2 := continuousAt_id.norm.eventually
    (gt_mem_nhds (by change ‖x‖ < (2:ℝ); rw [hx]; norm_num))
  filter_upwards [h₁,h₂] with y hy hy'
  have ha := (small n).zero_of_le_dist (x:=y) (by simpa [small] using hy.le)
  have hb := (large n).one_of_mem_closedBall (x:=y) (by simpa [large] using hy'.le)
  simp [annulus,ha,hb,NormedSpace.normalize]

theorem annulus_even (he : SymmetricData f) (x : Ambient n) :
    annulus f (-x) = annulus f x := by
  by_cases hx : x = 0
  · simp [hx]
  have h := he _ (show ‖‖x‖⁻¹ • x‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [annulus,annulus,ContDiffBump.neg,ContDiffBump.neg,norm_neg,smul_neg,h]

theorem annulus_compact (f : Ambient n → ℝ) : HasCompactSupport (annulus f) :=
  (large n).hasCompactSupport.mul_right (f' := fun x => (1 - small n x) * f (‖x‖⁻¹ • x))

theorem annulus_regular {m : ℕ}
    (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ m f x) : ContDiff ℝ m (annulus f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : annulus f =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(small n).eventuallyEq_one_of_mem_ball
        (Metric.mem_ball_self (small n).rIn_pos)] with x he
      simp only [annulus,he,Pi.one_apply,sub_self,zero_mul,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  have hn : ContDiffAt ℝ m (fun y : Ambient n => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hp : ContDiffAt ℝ m (fun y : Ambient n => ‖y‖⁻¹ • y) x :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hh := hd _ (show ‖‖x‖⁻¹ • x‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) hx)
  exact (large n).contDiffAt.mul ((contDiffAt_const.sub (small n).contDiffAt).mul
    (hh.comp (f := fun y : Ambient n => ‖y‖⁻¹ • y) x hp))

def mollify (φ : ContDiffBump (0 : Ambient n)) (g : Ambient n → E) :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] g

theorem mollify_even (φ : ContDiffBump (0 : Ambient n)) (he : ∀ x, f (-x) = f x) :
    SymmetricData (mollify φ f) := by
  intro x _
  exact convolution_neg_of_neg_eq _ (Eventually.of_forall φ.normed_neg) (Eventually.of_forall he)

omit [CompleteSpace E] in
theorem mollify_smooth (φ : ContDiffBump (0 : Ambient n)) (hg : Continuous g) :
    ContDiff ℝ ∞ (mollify φ g) :=
  (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (lsmul ℝ ℝ) φ.contDiff_normed hg.locallyIntegrable

omit [CompleteSpace E] in
theorem mollify_deriv (φ : ContDiffBump (0 : Ambient n)) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    fderiv ℝ (mollify φ g) = mollify φ (fderiv ℝ g) := by
  funext x
  have hh := hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    (φ.continuous_normed (μ := volume)).locallyIntegrable hg x
  exact hh.fderiv

theorem small_error (hg : Continuous g) (hc : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ φ : ContDiffBump (0 : Ambient n),
      φ.rOut ≤ δ → ∀ x, dist (mollify φ g x) (g x) ≤ ε := by
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hg) ε hε
  refine ⟨δ,hδ,fun φ hφ x => ?_⟩
  exact ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable
    (fun z hz => (he ((Metric.mem_ball.mp hz).trans_le hφ)).le)

/-- Uniform C² approximation of the extension in the ambient space. -/
theorem approximate_raw (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x)
    {ε : ℝ} (hε : 0 < ε) : ∃ u : Ambient n → ℝ, (SymmetricData f → SymmetricData u) ∧ ContDiff ℝ ∞ u ∧
      ∀ x, dist (u x) (annulus f x) ≤ ε ∧
        dist (fderiv ℝ u x) (fderiv ℝ (annulus f) x) ≤ ε ∧
        dist (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ (annulus f)) x) ≤ ε := by
  have hc := annulus_compact f
  have hh : ContDiff ℝ 2 (annulus f) := annulus_regular (m := 2) hd
  have h₁ : ContDiff ℝ 1 (fderiv ℝ (annulus f)) := hh.fderiv_right (by norm_num)
  obtain ⟨a,ha,ha'⟩ := small_error hh.continuous hc hε
  obtain ⟨b,hb,hb'⟩ := small_error h₁.continuous (hc.fderiv ℝ) hε
  obtain ⟨c,hc₀,hc'⟩ := small_error (h₁.continuous_fderiv one_ne_zero)
    ((hc.fderiv ℝ).fderiv ℝ) hε
  let δ := min a (min b c)
  have hδ : 0 < δ := lt_min ha (lt_min hb hc₀)
  let φ : ContDiffBump (0 : Ambient n) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨mollify φ (annulus f),fun he => mollify_even φ (annulus_even he),mollify_smooth φ hh.continuous,?_⟩
  intro x
  rw [mollify_deriv φ (hh.of_le (by norm_num)) hc,mollify_deriv φ h₁ (hc.fderiv ℝ)]
  exact ⟨ha' φ (min_le_left _ _) x,hb' φ ((min_le_right _ _).trans (min_le_left _ _)) x,
    hc' φ ((min_le_right _ _).trans (min_le_right _ _)) x⟩

theorem approximate (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) (he : SymmetricData f)
    {ε : ℝ} (hε : 0 < ε) : ∃ u : Ambient n → ℝ, SymmetricData u ∧ ContDiff ℝ ∞ u ∧
      ∀ x, dist (u x) (annulus f x) ≤ ε ∧
        dist (fderiv ℝ u x) (fderiv ℝ (annulus f) x) ≤ ε ∧
        dist (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ (annulus f)) x) ≤ ε := by
  obtain ⟨u,hu,hd',hb⟩ := approximate_raw hd hε
  exact ⟨u,hu he,hd',hb⟩

private theorem common_bound (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) :
    ∃ B > 0, ∀ x, ‖x‖ = 1 → |annulus f x| + ‖fderiv ℝ (annulus f) x‖ +
      ‖fderiv ℝ (fderiv ℝ (annulus f)) x‖ + 1 ≤ B := by
  let G := fun x => |annulus f x| + ‖fderiv ℝ (annulus f) x‖ +
    ‖fderiv ℝ (fderiv ℝ (annulus f)) x‖ + 1
  have hh : ContDiff ℝ 2 (annulus f) := annulus_regular (m := 2) hd
  have h₁ : ContDiff ℝ 1 (fderiv ℝ (annulus f)) := hh.fderiv_right (by norm_num)
  have hc : Continuous G := ((hh.continuous.abs.add h₁.continuous.norm).add
    (h₁.continuous_fderiv one_ne_zero).norm).add continuous_const
  obtain ⟨y,_,hmax⟩ := sphere_max fun x _ => hc.continuousAt (x := x)
  exact ⟨G y,by unfold G; positivity,hmax⟩

theorem close_bound {V : Type} [NormedAddCommGroup V] {a b : V} {ε : ℝ}
    (h : dist a b ≤ ε) (he : ε ≤ 1) : ‖a‖ ≤ ‖b‖ + 1 := by
  refine (norm_le_norm_add_norm_sub b a).trans (add_le_add le_rfl ?_)
  rw [← dist_eq_norm_sub,dist_comm]
  exact h.trans he

private theorem bound_second {B : ℝ} (hd : ContDiffAt ℝ 2 f x) (hx : ‖x‖ = 1)
    (h₁ : ‖fderiv ℝ f x‖ ≤ B) (h₂ : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (v : Ambient n) (hv : ‖v‖ = 1) :
    |Trace.second f x v| ≤ B + B := by
  have ha := (fderiv ℝ (fderiv ℝ f) x v).le_opNorm v
  have hb := (fderiv ℝ (fderiv ℝ f) x).le_opNorm v
  have hc := (fderiv ℝ f x).le_opNorm x
  rw [Real.norm_eq_abs,hv,mul_one] at ha
  rw [hv,mul_one] at hb
  rw [Real.norm_eq_abs,hx,mul_one] at hc
  rw [Trace.second,Trace.arc_second hd,Trace.dir_pair hd,Trace.dir]
  exact (abs_sub _ _).trans (add_le_add (ha.trans (hb.trans h₂)) (hc.trans h₁))

def DataBounds (f : Ambient n → ℝ) (m M : ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 → m ≤ f x ∧ f x ≤ M ∧ ‖sphericalGradient f x‖ ≤ M ∧
    ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |Trace.second f x v| ≤ M

/-- Smooth, positive and even approximants with uniform lower and C² bounds. -/
theorem smooth_sequence (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) (hp : Positive f)
    (he : SymmetricData f) :
    ∃ u : ℕ → Ambient n → ℝ, (∀ j, Positive (u j) ∧ SymmetricData (u j) ∧ ContDiff ℝ ∞ (u j)) ∧
      (∀ x, ‖x‖ = 1 → Tendsto (fun j => u j x) atTop (𝓝 (f x))) ∧
      ∃ m M, 0 < m ∧ 0 < M ∧ ∀ j, DataBounds (u j) m M := by
  obtain ⟨y,hy,hmin⟩ := sphere_min (f := f) fun x hx => (hd x hx).continuousAt
  obtain ⟨B,hB,hmax⟩ := common_bound hd
  let m := f y / 2
  have hm : 0 < m := half_pos (hp y hy)
  let ε (j : ℕ) := min m (1 / ((j : ℝ) + 1))
  have hε (j) : 0 < ε j := lt_min hm (by positivity)
  have he' (j) : ε j ≤ 1 :=
    (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < (j:ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  choose u hu using fun j => approximate hd he (hε j)
  have hl (j) (x) (hx : ‖x‖ = 1) : m ≤ u j x := by
    have hh := ((hu j).2.2 x).1
    rw [annulus_eq _ hx,Real.dist_eq] at hh
    have he'' := (abs_le.mp (hh.trans (min_le_left _ _))).1
    unfold m at *
    linarith [hmin x hx]
  refine ⟨u,fun j => ⟨fun x hx => hm.trans_le (hl j x hx),(hu j).1,(hu j).2.1⟩,
    ?_,m,B+B,hm,add_pos hB hB,?_⟩
  · intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) ?_
    intro j
    have hh := ((hu j).2.2 x).1
    rw [annulus_eq _ hx] at hh
    exact hh.trans (min_le_right _ _)
  intro j x hx
  obtain ⟨h₀,h₁,h₂⟩ := (hu j).2.2 x
  have hbx := hmax x hx
  have ha := close_bound h₀ (he' j)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at ha
  have hh₁ := norm_nonneg (fderiv ℝ (annulus f) x)
  have hh₂ := norm_nonneg (fderiv ℝ (fderiv ℝ (annulus f)) x)
  have hh₀ := abs_nonneg (annulus f x)
  have hbx' : ‖fderiv ℝ (u j) x‖ ≤ B := (close_bound h₁ (he' j)).trans (by linarith)
  have hbx'' : ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B := (close_bound h₂ (he' j)).trans (by linarith)
  refine ⟨hl j x hx, (le_abs_self _).trans (by linarith),
    (sphericalGradient_le _ hx).trans (hbx'.trans (le_add_of_nonneg_right hB.le)), ?_⟩
  exact fun v hv _ => bound_second ((hu j).2.1.contDiffAt.of_le (by simp)) hx hbx' hbx'' v hv

theorem smooth_approximation (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) (hp : Positive f)
    (he : SymmetricData f) :
    ∃ u : ℕ → Ambient n → ℝ, (∀ j, Positive (u j) ∧ SymmetricData (u j) ∧
        ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 4 (u j) x) ∧
      (∀ x, ‖x‖ = 1 → Tendsto (fun j => u j x) atTop (𝓝 (f x))) ∧
      ∃ m M, 0 < m ∧ 0 < M ∧ ∀ j x, ‖x‖ = 1 → m ≤ u j x ∧ u j x ≤ M ∧
        ‖sphericalGradient (u j) x‖ ≤ M ∧
        ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |Trace.second (u j) x v| ≤ M := by
  obtain ⟨u,hu,ht,hb⟩ := smooth_sequence hd hp he
  exact ⟨u,fun j => ⟨(hu j).1,(hu j).2.1,fun _ _ => (hu j).2.2.contDiffAt.of_le (by simp)⟩,ht,hb⟩

end PrescribedLp.Approximation
