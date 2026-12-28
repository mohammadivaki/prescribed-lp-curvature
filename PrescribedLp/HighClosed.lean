import PrescribedLp.UniformCompact
import PrescribedLp.HighParameter
import PrescribedLp.PathData

/-! # Closedness of the continuation interval in C^{5,α} -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical PrescribedLp.Uniform

variable {n k : ℕ} {α : ℝ≥0} {q δ : ℝ} {v g s : Ambient n → ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12

/-- The data in (3.3) have uniform positive lower bounds and uniform C⁴ bounds. -/
theorem eq_3_3_data (hv : Positive v) (hg : Positive g) (hv' : Smooth 4 v) (hg' : Smooth 4 g) :
    ∃ a M, 0 < a ∧ 0 < M ∧ ∀ t : unitInterval,
      Datum 4 (blend v t ∘ NormedSpace.normalize) a M ∧
      Datum 4 (blend g t ∘ NormedSpace.normalize) a M := by
  obtain ⟨a,M,ha,hM,hvB⟩ := path_data (G:=blend v)
    (fun t _ => blend_regular hv' t) (fun _ => blend_pos hv)
  obtain ⟨b,N,hb,_,hgB⟩ := path_data (G:=blend g)
    (fun t _ => blend_regular hg' t) (fun _ => blend_pos hg)
  exact ⟨min a b,max M N,lt_min ha hb,hM.trans_le (le_max_left _ _),fun t =>
    ⟨datum_mono (hvB t t.prop) (min_le_left _ _) (le_max_left _ _),
      datum_mono (hgB t t.prop) (min_le_right _ _) (le_max_right _ _)⟩⟩

/-- For a convergent sequence of parameters, choose a subsequence of solutions
converging in the Banach space on p. 10. The uniform lower eigenvalue bound in
Corollary 3.2 ensures that the limit is admissible. -/
theorem eq_3_3_select (E : HolderModel n 5 0 α ℝ)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : Smooth 4 v) (hg' : Smooth 4 g)
    {t : ℕ → unitInterval} {z : unitInterval} (ht : Tendsto t atTop (𝓝 z))
    {S : ℕ → Ambient n → ℝ} (hd : ∀ i, ClassOn 5 α (S i))
    (hs : ∀ i, Auxiliary k q (blend v (t i)) (blend g (t i)) (S i)) :
    ∃ (u : ℕ → E.E) (w : E.E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 w) ∧ (∀ i x, ‖x‖ = 1 → E.read (u i) x = S i x) ∧
      Auxiliary k q (blend v z) (blend g z) (E.read w) := by
  obtain ⟨a,M,ha,hM,hD⟩ := eq_3_3_data hv hg hv' hg'
  choose r he using fun i => E.realize hα hα'.le (hd i)
  have he' (i x) (hx : ‖x‖ = 1) : E.read (r i) x = S i x := by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (E.read_apply _ p).trans (he i p)
  have hr (u) : Smooth 4 (E.read u) := fun x hx => (E.regular u x hx).cont.of_le (by norm_num)
  have hr' (u) : Smooth 2 (E.read u) := (hr u).lower (by norm_num)
  have hsol (i) : Auxiliary k q (blend v (t i) ∘ NormedSpace.normalize)
      (blend g (t i) ∘ NormedSpace.normalize) (E.read (r i)) := by
    have H := (hs i).replace_support (regular_of_contDiffAt (hr' (r i)))
      (fun x hx => (he' i x hx).symm)
    exact H.change_data (fun x hx => by rw [Function.comp_apply,on_unit hx])
      (fun x hx => by rw [Function.comp_apply,on_unit hx])
  obtain ⟨u,w,φ,hφ,ht',hu⟩ := compact_auxiliary E hk0 hk hq hα hα' ha hM
    (fun j => (hD (t j)).1) (fun j => (hD (t j)).2)
    (fun j => E.ray (by decide) (r j)) (fun j => hr (r j)) hsol
  have heq (i x) (hx : ‖x‖ = 1) := (hu i x hx).trans (he' i x hx)
  refine ⟨u,w,φ,hφ,ht',heq,?_⟩
  have haux (i) := (hs i).replace_support (regular_of_contDiffAt (hr' (u i)))
    (fun x hx => (heq i x hx).symm)
  obtain ⟨A,hA,hest⟩ := eq_3_3_uniform hk0 hk hq hv hg
    (hv'.lower (by norm_num)) (hg'.lower (by norm_num))
  exact auxiliary_limit hk hA
    (fun j => hest _ (t (φ j)).prop _ (hr _) (haux (φ j))) (fun j => haux (φ j))
    (blend_pos hv z.prop)
    (fun x _ => (blend_pointwise ht v x).comp hφ.tendsto_atTop)
    (fun x _ => (blend_pointwise ht g x).comp hφ.tendsto_atTop)
    (fun j => hr' (u (φ j))) (hr' w) (E.jet_limit (by decide) hα'.le ht')

theorem highParameters_closed (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : Smooth 4 v) (hg' : Smooth 4 g) :
    IsClosed (highParameters k q α v g) := by
  apply isSeqClosed_iff_isClosed.mp
  intro t z ht hlim
  change ∀ i, ∃ s, ClassOn 5 α s ∧ Auxiliary k q (blend v (t i)) (blend g (t i)) s at ht
  choose S hd hs using ht
  let E := HolderModel.ofOrder n hα hα'.le 5 0 ℝ
  obtain ⟨_,w,_,_,_,_,hw⟩ := eq_3_3_select E hk0 hk hq hα hα' hv hg hv' hg' hlim hd hs
  exact ⟨E.read w,E.regular w,hw⟩

end PrescribedLp
