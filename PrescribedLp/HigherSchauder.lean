import PrescribedLp.LinearCommutation

/-! # Interior Schauder regularity without loss of exponent

We assume that the classical derivatives through order m+2 exist.
The assertion concerns the Hölder exponent of the last derivative.
-/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000


theorem holder_local {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Ambient n → Y} (h : HolderRegularAt 0 α F x) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α F T := by
  obtain ⟨C,hC,U,hU,hh⟩ := h.holder
  refine ⟨U,hU,⟨C,hC⟩,HolderOnWith.of_dist_le fun y hy z hz => ?_⟩
  change dist (F y) (F z) ≤ C * dist y z ^ (α:ℝ)
  simpa only [dist_zero_jet] using hh y hy z hz

theorem coefficients_local (ha : ∀ i j, HolderRegularAt 0 α (fun y => a y i j) x) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α (fun y => a y i j) T := by
  choose T hT C hC using fun i : Idx n × Idx n => holder_local (ha i.1 i.2)
  obtain ⟨K,hK⟩ := (finite_range C).bddAbove
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ T i := eventually_all.mpr hT
  refine ⟨_,hn,K,fun i j => HolderOnWith.of_dist_le fun y hy z hz => ?_⟩
  exact ((hC (i,j)).dist_le (hy _) (hz _)).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (hK (mem_range_self (i,j)))) (Real.rpow_nonneg dist_nonneg _))

def positiveNear (a : Ambient n → EK.Mat n) (x : Ambient n) :=
  ∀ᶠ y in 𝓝 x, ∀ ξ : Ambient n, ξ ≠ 0 → 0 < (a y).toQuadraticForm' ξ

theorem schauder_zero (hα : 0 < α) (hα' : α < 1)
    (hp : positiveNear a x) (hu : ContDiffAt ℝ 2 u x)
    (ha : ∀ i j, HolderRegularAt 0 α (fun y => a y i j) x)
    (hf : HolderRegularAt 0 α (principalPart a u) x) : HolderRegularAt 2 α u x := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hu.eventually (by norm_num)) hp)
  have hc : ContDiffOn ℝ 2 u U := fun _ hy => ((hU hy).1).contDiffWithinAt
  have he : HolderRegularAt 0 α (fun y => ∑ i, ∑ j, a y i j •
      fderiv ℝ (fderiv ℝ u) y (axis i) (axis j)) x := by
    apply hf.congr
    filter_upwards [hu.eventually (by norm_num)] with y hy
    rw [principalPart_eq hy]
    rfl
  obtain ⟨T,hT,K,hK⟩ :=
    PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv
      (a:=a) (u:=u) hα hα' ho hc (fun _ hy => (hU hy).2) hx (coefficients_local ha)
      (holder_local he)
  exact ⟨hu,K,K.2,T,hT,fun _ hy _ hz => hK.dist_le hy hz⟩

theorem higher_schauder (hα : 0 < α) (hα' : α < 1)
    (hp : positiveNear a x) (hu : ContDiffAt ℝ (m+2) u x)
    (ha : ∀ i j, HolderRegularAt m α (fun y => a y i j) x)
    (hf : HolderRegularAt m α (principalPart a u) x) : HolderRegularAt (m+2) α u x := by
  have hδ := NNReal.coe_pos.mpr hα
  have hδ' : (α:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα'.le
  induction m generalizing u with
  | zero => exact schauder_zero hα hα' hp (by simpa using hu) ha hf
  | succ m ih =>
    have hu' : ContDiffAt ℝ (m+3) u x := by
      rw [Nat.cast_succ,add_assoc,show (1:WithTop ℕ∞)+2 = 3 by norm_num] at hu
      exact hu
    have hc : ContDiffAt ℝ (m+2+1) u x := by rw [add_assoc]; exact hu'
    have hm : ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun z => a z i j) y := by
      exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
        ((ha i j).cont.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)
    have ha' (i j) : HolderRegularAt m α (fun y => a y i j) x :=
      HolderRegularAt.of_contDiff hδ' (by simpa using (ha i j).cont)
    have hdir (v : Ambient n) : HolderRegularAt (m+2) α (dir v u) x := by
      apply ih (dir_reg hc le_rfl v) ha'
      apply (holder_sub hδ hδ' (dir_holder hδ hδ' hf v)
        (commutator_holder hδ hδ' hu' ha v)).congr
      have h₃ : ContDiffAt ℝ 3 u x := hu'.of_le (by simp)
      filter_upwards [hm,h₃.eventually (by norm_num)] with y hy hu''
      exact differentiated hu'' hy v
    exact HolderRegularAt.of_deriv hc (dual_components hδ hδ' hdir)

end PrescribedLp.Spherical
