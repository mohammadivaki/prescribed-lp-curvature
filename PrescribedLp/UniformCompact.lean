import PrescribedLp.HolderJets
import PrescribedLp.UniformAuxiliary

/-! # The uniform C⁵ estimate and compactness in the proof of Theorem 3.3 -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

open PrescribedLp.Uniform EK
variable {k : ℕ} {a M q : ℝ} {S V G : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12

/-- Apply the uniform higher estimate also with an exponent β between α
and one. Compactness in C^{5,α} follows by taking scalar components. -/
theorem compact_auxiliary (E : HolderModel n 5 0 α ℝ)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (ha : 0 < a) (hM : 0 < M)
    (hv : ∀ j, Datum 4 (V j) a M) (hg : ∀ j, Datum 4 (G j) a M)
    (hr : ∀ j, Ray (S j)) (hd : ∀ j, Smooth 4 (S j))
    (hs : ∀ j, Auxiliary k q (V j) (G j) (S j)) :
    ∃ (u : ℕ → E.E) (w : E.E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 w) ∧ ∀ i x, ‖x‖ = 1 → E.read (u i) x = S i x := by
  obtain ⟨β,hab,hβ⟩ := exists_between hα'
  have h := auxiliary_family hk0 hk hq ha hM (fun j => (hv j).lower (by norm_num))
    (fun j => (hg j).lower (by norm_num)) hr hd hs
  have hc : ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn 5 δ (Uniform.bundle S) :=
    fun _ => h.regular (m:=3) (SphereBound.family_class (fun j => (hv j).toSphereBound))
      (SphereBound.family_class (fun j => (hg j).toSphereBound))
  let L (i : ℕ) := ContinuousMap.evalCLM ℝ (M:=ℝ) (idx i)
  have he (i) : ‖L i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      rw [one_mul]; exact r.norm_coe_le_norm (idx i)
  obtain ⟨u,w,φ,hφ,ht,hu⟩ := E.select hα hab hβ.le
    (hc α (NNReal.coe_pos.mpr hα) (NNReal.coe_lt_coe.mpr hα'))
    (hc β (NNReal.coe_pos.mpr (hα.trans hab)) (NNReal.coe_lt_coe.mpr hβ)) he
  obtain ⟨_,_,hS⟩ := h.radial
  refine ⟨u,w,φ,hφ,ht,fun i x hx => ?_⟩
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  exact ((E.read_apply _ p).trans (hu i p)).trans
    (SphereBound.bundle_eq hS (point_ne p) i)

end PrescribedLp.Spherical
