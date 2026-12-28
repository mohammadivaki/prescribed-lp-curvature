import PrescribedLp.Theorem25
import PrescribedLp.UniformAuxiliary

/-! # The uniform form of Theorem 3.3 -/
open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical PrescribedLp.Uniform

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {n k ℓ : ℕ} {a M p q δ : ℝ} {f s : Ambient n → ℝ}
set_option maxHeartbeats 850000

/-- Proposition 3.1 and Corollary 3.2. The same constant works for all k and q
under C² bounds and positive lower bounds for the two data. -/
theorem proposition_3_1_corollary_3_2 (n : ℕ) (ha : 0 < a) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ k, 1 ≤ k → k < n → ∀ q : ℝ, 1 < q →
      ∀ v g s : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 2 v →
      ContMDiff (𝓡 n) 𝓘(ℝ) 2 g → (∀ x, a ≤ v x) → (∀ x, a ≤ g x) →
      SphereNormLE 2 v M → SphereNormLE 2 g M → ContMDiff (𝓡 n) 𝓘(ℝ) 4 s →
      Auxiliary k q (sphereExtend v) (sphereExtend g) (sphereExtend s) →
      AuxiliaryEstimates (sphereExtend v) (sphereExtend s) C := by
  obtain ⟨C,hC,hb⟩ := uniform_auxiliary n ha hM
  refine ⟨C,hC,fun k hk0 hk q hq v g s hv hg hl hl' hnv hng hs =>
    hb k hk0 hk.le q hq _ _ _ (hnv.datum hl hv)
    (hng.datum hl' hg) ?_⟩
  exact fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h; simp [h] at hx) (hs _)

theorem auxiliary_holder_bound (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ < 1) (ha : 0 < a) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ v g s : Ambient n → ℝ, Datum 4 v a M → Datum 4 g a M →
      Ray s → Smooth 4 s → Auxiliary k q v g s → HolderBound 5 δ s C := by
  let P (z : (Ambient n → ℝ) × (Ambient n → ℝ) × (Ambient n → ℝ)) :=
    Datum 4 z.1 a M ∧ Datum 4 z.2.1 a M ∧ Ray z.2.2 ∧ Smooth 4 z.2.2 ∧
      Auxiliary k q z.1 z.2.1 z.2.2
  suffices ∃ B, 0 < B ∧ ∀ z, P z → HolderBound 5 δ z.2.2 B by
    obtain ⟨B,hB,hb⟩ := this
    exact ⟨B,hB,fun v g s hv hg hr hd hs => hb (v,g,s) ⟨hv,hg,hr,hd,hs⟩⟩
  refine uniform_of_sequences (P:=P) (B:=fun z c => HolderBound 5 δ z.2.2 c)
    (fun _ _ _ hle h => bound_mono h hle) ?_
  intro z hz
  let D (i) := (z i).1
  let F (i) := (z i).2.1
  let S (i) := (z i).2.2
  have hv (j) : Datum 4 (D j) a M := (hz j).1
  have hg (j) : Datum 4 (F j) a M := (hz j).2.1
  have h := auxiliary_family (D:=D) (F:=F) (S:=S) hk0 hk hq ha hM
    (fun j => (hv j).lower (by norm_num)) (fun j => (hg j).lower (by norm_num))
    (fun j => (hz j).2.2.1) (fun j => (hz j).2.2.2.1) (fun j => (hz j).2.2.2.2)
  have hc := h.regular (m:=3) (SphereBound.family_class (fun j => (hv j).toSphereBound))
    (SphereBound.family_class (fun j => (hg j).toSphereBound)) hδ hδ'
  exact h.bounds hc hδ

/-- Theorem 3.3 with the dependence on the positive lower bounds and
the C⁴ norms of v and g made explicit. Uniqueness concerns the values on
the sphere. The auxiliary solution is extended with degree zero. -/
theorem theorem_3_3_uniform (hk0 : 1 ≤ k) (hk : k < n) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ < 1) (ha : 0 < a) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ v g : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 4 v →
      ContMDiff (𝓡 n) 𝓘(ℝ) 4 g → (∀ x, a ≤ v x) → (∀ x, a ≤ g x) →
      SphereNormLE 4 v M → SphereNormLE 4 g M →
      ∃ s, Auxiliary k q (sphereExtend v) (sphereExtend g) s ∧ Ray s ∧
        (∀ w, Auxiliary k q (sphereExtend v) (sphereExtend g) w →
          ∀ x, ‖x‖ = 1 → s x = w x) ∧ ClassOn 5 δ s ∧ HolderBound 5 δ s C := by
  obtain ⟨C,hC,hb⟩ := auxiliary_holder_bound hk0 hk.le hq hδ hδ' ha hM
  refine ⟨C,hC,fun v g hd hd' hl hl' hv hg => ?_⟩
  have hv' := hv.datum hl hd
  have hg' := hg.datum hl' hd'
  obtain ⟨s,hs,hr,hu,hc⟩ := theorem_3_3 hk0 hk.le hq (hv'.positive ha) (hg'.positive ha)
    (fun x hx => hv'.smooth x (by intro h; simp [h] at hx))
    (fun x hx => hg'.smooth x (by intro h; simp [h] at hx))
  have hs' := (hc δ hδ hδ').1
  exact ⟨s,hs,hr,hu,hs',hb _ _ _ hv' hg' hr
    (fun x hx => (hs' x hx).cont.of_le (by norm_num)) hs⟩

end PrescribedLp
