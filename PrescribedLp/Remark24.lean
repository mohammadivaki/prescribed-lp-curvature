import PrescribedLp.ConeBounds
import PrescribedLp.Theorem25

/-! # Remark 2.4 on the round sphere -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000
open Metric TauCeti EK Spherical PrescribedLp.Uniform
open scoped NNReal Manifold

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

theorem SpeedEquation.extension (hp : SpeedEquation F p b s) : SpeedEquation F p b (extend s) := by
  refine ⟨⟨fun y hy => ?_, fun y v hy hv h => ?_⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hn := (continuousAt_id (x := y)).norm
    have hc : ContinuousAt (fun z : Ambient n => ‖z‖⁻¹ • z) y :=
      (hn.inv₀ (by simp [hy])).smul continuousAt_id
    exact hn.mul ((hp.regular.1 _ (by simp [hy] : ‖‖y‖⁻¹ • y‖ = 1)).comp (f := fun z : Ambient n => ‖z‖⁻¹ • z) hc)
  · rw [extend_arc _ hy hv h]
    exact hp.regular.2 y v hy hv h
  · rw [extend_eq _ hy]
    exact hp.positive y hy
  · rw [extend_eq _ (show ‖-y‖ = 1 by simpa),extend_eq _ hy]
    exact hp.even y hy
  obtain ⟨r,hr,hr',he⟩ := hp.equation _ hy
  refine ⟨r, hr.congr ?_, hr', ?_⟩
  · intro v hv ho
    rw [radiiForm,radiiForm,extend_arc _ hy hv ho,extend_eq _ hy]
  · rwa [extend_eq _ hy]

theorem EK.Field.data_bound (h : EK.Field b m M) (hm : 0 < m) (hM : 0 ≤ M) :
    DataBound b (M/m) := by
  intro x hx v hv ht
  have hp := hm.trans_le (h.lower _ hx)
  constructor
  · rw [abs_div, abs_of_pos hp, Trace.first, (along_arc
      ((h.smooth x hx).differentiableAt (by simp)) v).deriv, ← sphericalGradient_pair b ht]
    exact div_le_div₀ hM ((abs_real_inner_le_norm (sphericalGradient b x) v).trans
      (by simpa [hv] using h.grad x hx)) hm (h.lower _ hx)
  · apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_div,abs_of_pos hp]
    exact div_le_div₀ hM (h.hess _ hx _ hv ht) hm (h.lower _ hx)

/-- Remark 2.4. The estimates for the support function and its derivatives
through order two hold uniformly over all positive, symmetric, normalized,
concave speeds of degree one. Here the exponent is `(p-1)/k` in (1.1)
and the datum is the corresponding positive root. -/
theorem remark_2_4 (hn : 0 < n) (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < m) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ (F : (Fin n → ℝ) → ℝ), ConcaveSpeed F →
      ∀ b s : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 2 b →
      (∀ x, m ≤ b x) → SphereNormLE 2 b M → ContMDiff (𝓡 n) 𝓘(ℝ) 4 s →
      SpeedEquation F p (sphereExtend b) (sphereExtend s) →
      SphereNormLE 2 s C ∧ ∀ x : RoundSphere n, 1/C ≤ s x ∧ s x ≤ C := by
  have hM' : 0 < 2*M := by positivity
  obtain ⟨A,hA,hest⟩ := concave_speed_bounds hn hp hp' hm hM' (div_pos hM' hm).le
  obtain ⟨B,hB,hb⟩ := Uniform.radial_bound n hA
  refine ⟨max A B,lt_max_of_lt_left hA,fun F hc b s hd hf hN hs h => ?_⟩
  have hh := (hN.datum hf hd).field
  have hr := extend_ray (hs.of_le (m:=2) (by norm_num))
  have hs' : Smooth 4 (sphereExtend s) :=
    fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hs _)
  have he := hest F hc _ _ (fun y hy => ⟨hh.lower _ hy,
    (le_abs_self _).trans (hh.val _ hy)⟩) hh.smooth (hh.data_bound hm hM'.le)
    (extend_homogeneous _) (fun y hy => extend_regular hy (hs' y hy)) h.extension
  have he' : DataRange (sphereExtend s) (1/A) A := by
    intro x hx
    obtain ⟨hl,hu,hg,h₂⟩ := he x hx
    rw [extend_eq _ hx] at hl hu
    rw [extend_tangential hx ((hs' _ hx).of_le (by norm_num))] at hg
    refine ⟨hl,hu,hg,fun v hv ht => ?_⟩
    simpa only [Trace.second,extend_arc _ hx hv ht] using h₂ v hv ht
  have he'' := field_data (one_div_pos.mpr hA) he' (hs'.lower (by norm_num))
  have hbound := hb _ hr he''.toBounds
  refine ⟨fun i hi x hx => (hbound.bound i hi x hx).trans (le_max_right _ _),fun x => ?_⟩
  obtain ⟨hl,hu,_⟩ := he' x (norm_sphere_point x)
  rw [sphereExtend_coe] at hl hu
  exact ⟨(one_div_le_one_div_of_le hA (le_max_left A B)).trans hl,hu.trans (le_max_left _ _)⟩

end PrescribedLp
