import PrescribedLp.ClassicalApproximation

/-! # A classical solution of (2.1) with C² datum is C^{3,α} -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

theorem extend_same (h : ∀ x, ‖x‖ = 1 → s x = u x) : extend s = extend u := by
  funext x
  by_cases hx : x = 0
  · simp [hx,extend]
  rw [extend,extend,h (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜:=ℝ) hx)]

theorem ray_same (hs : Ray s) (hu : Ray u) (h : ∀ x, ‖x‖ = 1 → s x = u x)
    (hx : x ≠ 0) : s x = u x := by
  have hn := inv_pos.mpr (norm_pos_iff.mpr hx)
  rw [← hs.scale _ hn x,← hu.scale _ hn x,h (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜:=ℝ) hx)]

theorem Prescribed.regularization (h : Prescribed k p f s) (hk0 : 0 < k) (hk : k ≤ n)
    (hp : 1 < p) (hpk : p < k + 1) (hf : Positive f) (hf' : Smooth 2 f) (hs : Smooth 2 s) :
    (Ray s → ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn 3 δ s) ∧ Smooth 3 (extend s) ∧
      ∃ V G S, Regularization k (exponent k p) s (rootDatum k f) s V G S := by
  have he := (prescribed_iff_auxiliary hk0.ne' hk hf h.2.2.1).mp h
  have hg := rootDatum_positive hk hf
  have hd := rootDatum_smooth hk hf hf'
  have hq := (exponent_bounds hk0 hp hpk).1
  obtain ⟨V,G,S,γ,hγ,hγ',hc,hr⟩ := he.regularization hk0 hk hq h.2.1 hg hs hd
  obtain ⟨w,hw⟩ := hc.realize hγ hγ'.le
  have hw' (x : Ambient n) (hx : ‖x‖ = 1) : lift w x = s x :=
    (hw ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩).trans (extend_eq _ hx)
  have heq := (he.change_data (v':=lift w) (fun x hx => (hw' x hx).symm)
    (g':=rootDatum k f) (fun _ _ => rfl)).replace_support (lift_regular w)
      (fun x hx => (hw' x hx).symm)
  have hclass := fixed_regularity heq hk0 hk (zero_lt_one.trans hq) hγ hg (le_refl 2) hd
  refine ⟨?_,?_,V,G,S,hr⟩
  · intro hs' δ hδ hδ' x hx
    apply (hclass δ hδ hδ' x hx).congr
    filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
    exact (ray_same (lift_ray w) hs' hw' hy).symm
  · rw [← extend_same hw']
    exact fun _ hx => extend_regular hx ((hclass (1/2) (by norm_num) (by norm_num)) _ hx).cont

end PrescribedLp
