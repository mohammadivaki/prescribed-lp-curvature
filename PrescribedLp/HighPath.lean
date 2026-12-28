import PrescribedLp.HighParameter
import PrescribedLp.HighImplicit

/-! # Local C⁵ Hölder solutions along the path (3.3) -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {α : ℝ≥0} {q δ : ℝ} {v g s : Ambient n → ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12

namespace Spherical
variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)

theorem model_path (hα : 0 < α) (hα' : α ≤ 1) (hv' : Smooth 4 v) :
    ∃ V : ℝ → F.E, ContDiff ℝ ∞ V ∧
      ∀ t x, ‖x‖ = 1 → F.read (V t) x = blend v t x := by
  have hc : ClassOn 3 α v := ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα') hv'
  have hc' : ClassOn 3 α (fun _ : Ambient n => (1:ℝ)) :=
    ClassOn.of_smooth (NNReal.coe_le_coe.mpr hα') (fun _ _ => contDiffAt_const)
  obtain ⟨a,ha⟩ := F.realize hα hα' hc
  obtain ⟨b,hb⟩ := F.realize hα hα' hc'
  refine ⟨fun t : ℝ => t • a + (1-t) • b,by fun_prop,fun t x hx => ?_⟩
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  change F.read (t • a + (1-t) • b) p = blend v t p
  simp only [F.read_apply,map_add,map_smul,HolderSpace.add_apply,HolderSpace.smul_apply,
    ha,hb,smul_eq_mul,mul_one,blend]

include F in
theorem high_path_local (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : Smooth 4 v) (hg' : Smooth 4 g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : ClassOn 5 α s)
    (he : Auxiliary k q (blend v t) (blend g t) s) :
    ∃ U : ℝ → E.E, ContDiffAt ℝ ∞ U t ∧
      ∀ᶠ r in 𝓝 t, Auxiliary k q (blend v r) (blend g r) (E.read (U r)) := by
  obtain ⟨V,hV,eV⟩ := model_path F hα hα'.le hv'
  obtain ⟨G,hG,eG⟩ := model_path F hα hα'.le hg'
  obtain ⟨u,hu⟩ := E.realize hα hα'.le hs
  have hr : Regular (E.read u) := regular_of_contDiffAt
    fun _ hx => (E.regular u _ hx).cont.of_le (by norm_num)
  have he' := he.replace_support hr (fun x hx => by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact ((E.read_apply u p).trans (hu p)).symm)
  have hvp : Positive (F.read (V t)) := fun x hx =>
    (blend_pos hv ht _ hx).trans_eq (eV t _ hx).symm
  have hgp : Positive (F.read (G t)) := fun x hx =>
    (blend_pos hg ht _ hx).trans_eq (eG t _ hx).symm
  have h : HighSolves E F k q (V t,G t) u :=
    ⟨hvp,hgp,he'.change_data (fun _ hx => (eV _ _ hx).symm) (fun _ hx => (eG _ _ hx).symm)⟩
  obtain ⟨ψ,hψ,_,hs'⟩ := h.implicit E F hk0 hk (zero_lt_one.trans hq) hα hα'
  have hd := (hV.prodMk hG).contDiffAt (x:=t)
  refine ⟨fun r => ψ (V r,G r),hψ.comp t hd,?_⟩
  filter_upwards [hd.continuousAt.eventually hs'] with r hr'
  exact hr'.2.2.change_data (eV r) (eG r)

end Spherical

theorem highParameters_open (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (hv : Positive v) (hg : Positive g)
    (hv' : Smooth 4 v) (hg' : Smooth 4 g) :
    IsOpen (highParameters k q α v g) := by
  let E := HolderModel.ofOrder n hα hα'.le 5 0 ℝ
  let F := HolderModel.ofOrder n hα hα'.le 3 0 ℝ
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨s,hs,he⟩
  obtain ⟨U,_,hU⟩ := high_path_local E F hk0 hk hq hα hα' hv hg hv' hg' t.prop hs he
  filter_upwards [(continuous_subtypeVal.tendsto t).eventually hU] with r hr
  exact ⟨_,E.regular (U r),hr⟩

end PrescribedLp
