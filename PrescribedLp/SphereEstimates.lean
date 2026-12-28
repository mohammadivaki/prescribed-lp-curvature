import PrescribedLp.Theorem25

/-! # The estimates of §2 on the round sphere -/
open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff Manifold InnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical PrescribedLp.Uniform

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {n k ℓ : ℕ} {a M p q δ : ℝ} {f s : Ambient n → ℝ}
set_option maxHeartbeats 850000


/-- Lemma 2.2. The constant β is common to all data with the prescribed
C¹ bound and positive lower bound, in every dimension n > k. -/
theorem lemma_2_2 {γ : ℝ} (hk0 : 1 ≤ k)
    (_hp : 1 < p) (hpk : p < k + 1) (hγ : 0 < γ) (hγk : γ < 2*(p-1)/k)
    (ha : 0 < a) {N : ℝ} :
    ∃ B, 2 ≤ B ∧ ∀ n : ℕ, k < n → ∀ f s : RoundSphere n → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) 1 f →
      (∀ x, a ≤ f x) → SphereNormLE 1 f N → ContMDiff (𝓡 n) 𝓘(ℝ) 3 s →
      Prescribed k p (sphereExtend f) (sphereExtend s) →
      ∀ R, (∀ x, s x ≤ R) → ∀ x : RoundSphere n,
      (s x ^ 2 + ‖sphericalGradient (sphereExtend s) x‖ ^ 2) / s x ^ γ ≤ B * R ^ (2 - γ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hl := (lt_div_iff₀ hk').mp hγk
  refine ⟨beta p k γ (N/a),beta_ge_two (by linarith only [hl]) hγ,
    fun n hk f s hd hf hn hs he R hR x => ?_⟩
  have hh := hn.datum hf hd
  have hv : Smooth 3 (sphereExtend s) :=
    fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hs _)
  have hg (y : Ambient n) (hy : ‖y‖ = 1) :
      ‖sphericalGradient (sphereExtend f) y‖ ≤ N := by
    refine (sphericalGradient_le _ hy).trans ?_
    simpa only [norm_iteratedFDeriv_one] using hn 1 le_rfl _ hy
  have hu (y : Ambient n) (hy : ‖y‖ = 1) : sphereExtend s y ≤ R := by
    let z : RoundSphere n := ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
    exact (sphereExtend_coe s z).le.trans (hR z)
  have he' := (Gradient.lemma_2_2 hk.le hk0 hpk hγ hγk hv he
    (fun _ hx => (hh.smooth _ (by intro h; simp [h] at hx)).differentiableAt (by simp))
    ha hh.lower_bound hg hu).2 x (norm_sphere_point x)
  simpa only [sphereExtend_coe] using he'

/-- Proposition 2.3. We measure the C² norm by the derivatives of the
degree-zero extension. The lower bound for the radii holds in every unit
tangent direction. -/
theorem proposition_2_3 (hk0 : 1 ≤ k) (hk : k < n)
    (hp : 1 < p) (hpk : p < k + 1) (ha : 0 < a) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ f s : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 2 f →
      (∀ x, a ≤ f x) → SphereNormLE 2 f M → ContMDiff (𝓡 n) 𝓘(ℝ) 2 s →
      Prescribed k p (sphereExtend f) (sphereExtend s) →
      SphereNormLE 2 s C ∧ ∀ x : RoundSphere n, 1/C ≤ s x ∧ s x ≤ C ∧
        ∀ v, ‖v‖ = 1 → ⟪(x:Ambient n),v⟫_ℝ = 0 →
          1/C ≤ radiiForm (sphereExtend s) (sphereExtend s) x v := by
  obtain ⟨A,hA,hest⟩ := classical_estimates hk0 hk.le hp hpk ha (by positivity : 0 < 2*M)
  obtain ⟨B,hB,hb⟩ := Uniform.radial_bound n hA
  refine ⟨max A B,lt_max_of_lt_left hA,fun f s hd hf hn hs h => ?_⟩
  have hh := (hn.datum hf hd).field
  have hr := extend_ray hs
  obtain ⟨hv,he⟩ := hest _ _ hh hr h
  have hs' := hb _ hr (field_solution hA he hv).toBounds
  refine ⟨fun i hi x hx => (hs'.bound i hi x hx).trans (le_max_right _ _),fun x => ?_⟩
  obtain ⟨hl,hu,_,ht⟩ := he x (norm_sphere_point x)
  rw [sphereExtend_coe] at hl hu
  have hd' := one_div_le_one_div_of_le hA (le_max_left A B)
  exact ⟨hd'.trans hl,hu.trans (le_max_left _ _),fun v hv ht' => hd'.trans (ht v hv ht').1⟩

end PrescribedLp
