import PrescribedLp.EquivalentNorm
import PrescribedLp.DegreeData
import PrescribedLp.Theorem33

/-! # The uniform estimates, with five derivatives, on p. 11 -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Uniform

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

open NormedSpace

theorem same_bound {v : Ambient n → ℝ} (h : SphereBound m s M) (hv : Ray v)
    (he : ∀ x, ‖x‖ = 1 → s x = v x) : SphereBound m v M := by
  have hh (x : Ambient n) (hx : x ≠ 0) : v =ᶠ[𝓝 x] s := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [h.same hy,he _ (norm_sphere_point _)]
    exact (hv.scale _ (inv_pos.mpr (norm_pos_iff.mpr hy)) _).symm
  refine ⟨fun a ha x _ => by rw [hv.scale _ ha,pow_zero,one_smul],
    fun y hy => (h.smooth y hy).congr_of_eventuallyEq (hh _ hy),?_⟩
  intro i hi x hx
  rw [((hh x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).iteratedFDeriv ℝ i).eq_of_nhds]
  exact h.bound i hi x hx

theorem solution_bound {δ : ℝ} (hr : Ray s) (h : ClassOn 5 δ s) (hb : HolderBound 5 δ s M)
    (hl : ∀ x, ‖x‖ = 1 → a ≤ s x) : Datum 5 s a M := by
  have hs : EK.Smooth 5 s := fun x hx => (h _ hx).cont
  exact ⟨⟨fun c hc x _ => by rw [hr.scale _ hc,pow_zero,one_smul],
    fun _ hx => hr.smooth_away hs hx,hb.1⟩,hl⟩

theorem fixed_fifth (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hf : Positive f) (hd : EK.Smooth 4 f) :
    ∃ B, 0 < B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ {α : ℝ≥0}, 0 < α → ∀ u : C2 n α,
      EK.Smooth 4 (lift u) → SymmetricData (lift u) →
      Auxiliary k (exponent k p) (lift u) (blend (rootDatum k f) t) (lift u) →
        SphereBound 5 (Real.log ∘ lift u) B := by
  obtain ⟨A,hA,hest⟩ := fixed_point_uniform hk0 hk hp hpp hf (hd.lower (by norm_num))
  obtain ⟨a,M,ha,hM,htd⟩ := original_data hk hf hd
  obtain ⟨C,hC,hb⟩ := theorem_2_5_radial hk0 hk hp hpp (by norm_num : 2 ≤ 4)
    (by norm_num : 0 < (1:ℝ)/2) (by norm_num) ha hM
  obtain ⟨B,hB,hlog⟩ := log_bound n 5 (one_div_pos.mpr hA) C
  refine ⟨B,hB,fun t ht α hα u hu he hs => hlog _ ?_⟩
  have hp' := original_prescribed hk0 hk hf ht he hs
  have hq := zero_lt_one.trans (exponent_bounds hk0 hp hpp).1
  have hg : EK.Smooth 4 (blend (rootDatum k f) t) := fun x hx =>
    (blend_regular (rootDatum_smooth hk hf hd) t x hx).comp
      (f:=fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  have hc := fixed_regularity hs hk0 hk hq hα (blend_pos (rootDatum_positive hk hf) ht)
    (by norm_num : 2 ≤ 4) hg (1/2) (by norm_num) (by norm_num)
  exact solution_bound (lift_ray u) hc (hb _ _ (htd _ ht) (lift_ray u) hp')
    (fun x hx => (hest _ ht _ hu he hs x hx).1)

theorem auxiliary_fifth (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ v g s : Ambient n → ℝ, Datum 4 v a M → Datum 4 g a M →
      Ray s → Auxiliary k q v g s → SphereBound 5 (Real.log ∘ s) B := by
  obtain ⟨A,hA,hest⟩ := uniform_auxiliary n ha hM
  obtain ⟨C,hC,hb⟩ := auxiliary_holder_bound hk0 hk hq (by norm_num : 0 < (1:ℝ)/2)
    (by norm_num) ha hM
  obtain ⟨B,hB,hlog⟩ := log_bound n 5 (one_div_pos.mpr hA) C
  refine ⟨B,hB,fun v g s hv hg hr hs => ?_⟩
  obtain ⟨w,hw,hr',hu,hreg⟩ := theorem_3_3 hk0 hk hq (hv.positive ha) (hg.positive ha)
    (fun _ hx => hv.smooth _ (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)))
    (fun _ hx => hg.smooth _ (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)))
  have hc := (hreg (1/2) (by norm_num) (by norm_num)).1
  have hd : EK.Smooth 4 w := fun _ hx => (hc _ hx).cont.of_le (by norm_num)
  have hl := hest k hk0 hk q hq _ _ _ (hv.lower (by norm_num)) (hg.lower (by norm_num)) hd hw
  have hh := solution_bound hr' hc (hb _ _ _ hv hg hr' hd hw) (fun _ hx => (hl _ hx).1)
  have h' := same_bound hh.toSphereBound hr (hu _ hs)
  exact hlog _ ⟨h', fun x hx => by rw [← hu _ hs _ hx]; exact hh.lower_bound _ hx⟩

end PrescribedLp.Spherical
