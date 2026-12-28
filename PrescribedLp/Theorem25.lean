import PrescribedLp.UniformPrescribed

/-! # The uniform estimate of Theorem 2.5 -/
open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical PrescribedLp.Uniform

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {n k ℓ : ℕ} {a M p q δ : ℝ} {f s : Ambient n → ℝ}
set_option maxHeartbeats 850000

/-- The C^ℓ norm on the unit sphere is measured using the derivatives
of the extension homogeneous of degree zero. -/
def SphereNormLE (ℓ : ℕ) (f : RoundSphere n → ℝ) (M : ℝ) : Prop :=
  ∀ i ≤ ℓ, ∀ x : Ambient n, ‖x‖ = 1 → ‖iteratedFDeriv ℝ i (sphereExtend f) x‖ ≤ M

theorem SphereNormLE.datum {f : RoundSphere n → ℝ} (h : SphereNormLE ℓ f M)
    (hl : ∀ t, a ≤ f t) (hd : ContMDiff (𝓡 n) 𝓘(ℝ) ℓ f) :
    Datum ℓ (sphereExtend f) a M := by
  refine ⟨⟨fun c hc x _ => ?_,fun x hx => contDiffAt_sphereExtend hx (hd _),h⟩,fun x hx => ?_⟩
  · rw [sphereExtend_smul_of_pos _ hc,pow_zero,one_smul]
  · let t : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change a ≤ sphereExtend f t
    rw [sphereExtend_coe]
    exact hl _

theorem theorem_2_5_radial (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpk : p < k + 1)
    (hℓ : 2 ≤ ℓ) (hδ : 0 < δ) (hδ' : δ < 1) (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ f s : Ambient n → ℝ, Datum ℓ f a M → Ray s →
      Prescribed k p f s → HolderBound (ℓ+1) δ s B := by
  let P (z : (Ambient n → ℝ) × (Ambient n → ℝ)) :=
    Datum ℓ z.1 a M ∧ Ray z.2 ∧ Prescribed k p z.1 z.2
  suffices ∃ B, 0 < B ∧ ∀ z, P z → HolderBound (ℓ+1) δ z.2 B by
    obtain ⟨B,hB,hb⟩ := this
    exact ⟨B,hB,fun f s hf hr hs => hb (f,s) ⟨hf,hr,hs⟩⟩
  refine uniform_of_sequences (P:=P) (B:=fun z c => HolderBound (ℓ+1) δ z.2 c)
    (fun _ _ _ hle h => bound_mono h hle) ?_
  intro z hz
  let F (i) := (z i).1
  let S (i) := (z i).2
  have hh (i) : Datum ℓ (F i) a M := (hz i).1
  have h := prescribed_family (F:=F) (S:=S) hk0 hk hp hpk ha hM (fun j => (hh j).lower hℓ)
    (fun j => (hz j).2.1) (fun j => (hz j).2.2)
  have hg := root_class (F:=F) (m:=ℓ-1) hk ha hM (fun j => (hh j).lower (by omega)) (by omega)
  have hc := h.fixed_regular (by omega) hg δ hδ hδ'
  rw [show ℓ-1+2 = ℓ+1 by omega] at hc
  exact h.bounds hc hδ

/-- Theorem 2.5. The same constant works for all positive data with
the specified lower and C^ℓ bounds and all even solutions of (2.1). -/
theorem theorem_2_5 (hk0 : 1 ≤ k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hℓ : 2 ≤ ℓ) (hδ : 0 < δ) (hδ' : δ < 1) (ha : 0 < a) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ f s : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ℓ f →
      (∀ x, a ≤ f x) → SphereNormLE ℓ f M → ContMDiff (𝓡 n) 𝓘(ℝ) 2 s →
      Prescribed k p (sphereExtend f) (sphereExtend s) → HolderBound (ℓ+1) δ (sphereExtend s) C := by
  obtain ⟨C,hC,hb⟩ := theorem_2_5_radial hk0 hk.le hp hpk hℓ hδ hδ' ha hM
  exact ⟨C,hC,fun f s hd hl hf hs => hb _ _ (hf.datum hl hd) (extend_ray hs)⟩

end PrescribedLp
