import PrescribedLp.AuxiliaryLimit
import PrescribedLp.ContinuationData

/-! # The method of continuity, (3.3) and Theorem 3.3 -/

open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {q A m M : ℝ} {β : ℝ≥0} {v g s : Ambient n → ℝ}


def parameters (k : ℕ) (q : ℝ) (v g : Ambient n → ℝ) : Set unitInterval :=
  {t | ∃ s, Smooth 4 s ∧ Auxiliary k q (blend v t) (blend g t) s}

theorem parameters_open (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 2 β v) (hg' : ClassOn 2 β g) : IsOpen (parameters k q v g) := by
  obtain ⟨α,hα,hαβ⟩ := exists_between hβ
  have hl := hαβ.trans_le hβ'
  obtain ⟨a,ha⟩ := ClassOn.matches (m:=1) hv' hg' hl.le
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨s,h₄,hs⟩
  obtain ⟨u,hu⟩ := smooth_value hl.le (f:=s) (h₄.lower (by norm_num))
  have he := (path_matches ha t).solves (u:=u) (hk0.trans_le hk) hk hl.le
    (blend_pos hv t.prop) (blend_pos hg t.prop) hs (fun p => by rw [lift_coe,hu])
  have hc : Continuous (fun t : unitInterval => path a t) :=
    (path_continuous a).comp continuous_subtypeVal
  filter_upwards [(hc.tendsto t).eventually (he.implicit hk0 hk hq hα hl).2] with z hz
  have heq := hz.auxiliary (hk0.trans_le hk) hk hl.le (path_matches ha z)
  exact ⟨_,fourth_of_solution heq hk0 hk hq (blend_pos hv z.prop) (blend_pos hg z.prop)
    hα hβ hβ' (hv'.blend hβ hβ' z) (hg'.blend hβ hβ' z),heq⟩

theorem parameters_closed (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 2 β v) (hg' : ClassOn 2 β g) : IsClosed (parameters k q v g) := by
  have hv₂ : Smooth 2 v := fun x hx => (hv' x hx).cont
  have hg₂ : Smooth 2 g := fun x hx => (hg' x hx).cont
  obtain ⟨A,hA,hest⟩ := eq_3_3_uniform hk0 hk hq hv hg hv₂ hg₂
  obtain ⟨a,b,ha,hb,hvB⟩ := field_family (smooth_blend hv₂) hv
  obtain ⟨c,d,hc,_,hgB⟩ := field_family (smooth_blend hg₂) hg
  apply isSeqClosed_iff_isClosed.mp
  intro t z ht hlim
  change ∀ j, ∃ s, Smooth 4 s ∧ Auxiliary k q (blend v (t j)) (blend g (t j)) s at ht
  choose S hS he using ht
  obtain ⟨s,w,γ,hw,hγ,hγ',hr,_,hsol⟩ := auxiliary_selection
    (V:=fun i => blend v (t i)) (G:=fun i => blend g (t i))
    hk0 hk (lt_min ha hc) (hb.trans_le (le_max_left b d)) hA
    (fun j => (hvB _ (t j).prop).enlarge (min_le_left _ _) (le_max_left _ _))
    (fun j => (hgB _ (t j).prop).enlarge (min_le_right _ _) (le_max_right _ _))
    hS he (fun j => hest _ (t j).prop _ (hS j) (he j))
  have hs := hsol (blend v z) (blend g z) (blend_pos hv z.prop)
    (fun x _ => (blend_pointwise hlim v x).comp hw.tendsto_atTop)
    (fun x _ => (blend_pointwise hlim g x).comp hw.tendsto_atTop)
  obtain ⟨u,hu⟩ := hr.realize hγ hγ'.le
  have hu' := hs.replace_support (lift_regular u)
    (fun x hx => (hu ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩).symm)
  exact ⟨_,fourth_of_solution hu' hk0 hk (zero_lt_one.trans hq)
    (blend_pos hv z.prop) (blend_pos hg z.prop) hγ hβ hβ'
    (hv'.blend hβ hβ' z) (hg'.blend hβ hβ' z),hu'⟩

theorem auxiliary_exists (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 2 β v) (hg' : ClassOn 2 β g) :
    ∃ s, Smooth 4 s ∧ Auxiliary k q v g s := by
  have hc : IsClopen (parameters k q v g) :=
    ⟨parameters_closed hk0 hk hq hβ hβ' hv hg hv' hg',
      parameters_open hk0 hk (zero_lt_one.trans hq) hβ hβ' hv hg hv' hg'⟩
  have h₀ : (0:unitInterval) ∈ parameters k q v g := by
    refine ⟨fun _ => 1,fun _ _ => contDiffAt_const,?_⟩
    simpa using auxiliary_start (n:=n) hk0.ne' hk q
  have h₁ : (1:unitInterval) ∈ parameters k q v g := by rw [hc.eq_univ ⟨_,h₀⟩]; trivial
  simpa [parameters] using h₁

theorem Spherical.Matches.solved {α : ℝ≥0} {a : Pair n α} (ha : Matches a v g)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : α ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 2 β v) (hg' : ClassOn 2 β g) :
    Solves k q a (solve k q a) ∧ Smooth 4 (lift (solve k q a)) := by
  obtain ⟨s,h₄,hs⟩ := auxiliary_exists hk0 hk hq hβ hβ' hv hg hv' hg'
  obtain ⟨u,hu⟩ := smooth_value hα (f:=s) (h₄.lower (by norm_num))
  have he := ha.solves (u:=u) (hk0.trans_le hk) hk hα hv hg hs (fun p => by rw [lift_coe,hu])
  rw [he.eq hk (zero_lt_one.trans hq)]
  refine ⟨he,?_⟩
  intro x hx
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  apply ((h₄ _ (NormedSpace.norm_normalize hn)).comp (f:=NormedSpace.normalize) x
    (((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hn] with y hy
  rw [lift_point u hy,hu]
  rfl

end PrescribedLp
