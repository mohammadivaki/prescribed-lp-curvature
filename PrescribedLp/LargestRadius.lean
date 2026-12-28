import PrescribedLp.Lemma21
import PrescribedLp.TraceRadii
import PrescribedLp.TraceMaximum
import PrescribedLp.Height

/-! # The maximum of the largest principal radius in Lemma 2.1 -/

open Metric Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open ChouWang

set_option maxHeartbeats 550000

variable {n : ℕ} {x : Ambient n} {s : Ambient n → ℝ} {r : Fin n → ℝ}

def unitDirections (x : Ambient n) := {u : Ambient n | ‖u‖ = 1 ∧ ⟪x,u⟫ = 0}

def largestRadius (s : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  sSup (radiiForm s s x '' unitDirections x)

theorem HasRadii.largest (hr : HasRadii x (radiiForm s s x) r) (hn : 0 < n) :
    largestRadius s x = r ⟨n-1,by omega⟩ := by
  let i : Fin n := ⟨n-1,by omega⟩
  have hb (v : Ambient n) (hv : v ∈ unitDirections x) :
      radiiForm s s x v ≤ r i := hr.le_last hn hv.1 hv.2
  obtain ⟨L,hl,hd,h⟩ := (hr i).1
  have hpos : 0 < finrank ℝ L := by have hi := i.isLt; omega
  have := (finrank_pos_iff (R:=ℝ) (M:=L)).mp hpos
  obtain ⟨v,hv⟩ := exists_ne (0:L)
  let u := (‖v‖⁻¹ : ℝ) • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  have hu' : u.val ∈ unitDirections x := ⟨hu,mem_tang.mp (hl u.prop)⟩
  have he : IsGreatest (radiiForm s s x '' unitDirections x) (r i) := by
    refine ⟨⟨u,hu',le_antisymm (hb u hu') (h u u.prop hu)⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hb w hw
  exact he.csSup_eq

theorem unitDirections_nonempty (hn : 0 < n) (hx : ‖x‖ = 1) :
    (unitDirections x).Nonempty := by
  have := (finrank_pos_iff (R:=ℝ) (M:=tang x)).mp (by rwa [tang_dim hx])
  obtain ⟨v,hv⟩ := exists_ne (0:tang x)
  let u := (‖v‖⁻¹ : ℝ) • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  exact ⟨u,hu,mem_tang.mp u.prop⟩

private theorem radius_continuous (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 s x) :
    ContinuousOn (fun z : Ambient n × Ambient n => radiiForm s s z.1 z.2)
      ((sphere (0:Ambient n) 1 ×ˢ sphere (0:Ambient n) 1) ∩
        {a : Ambient n × Ambient n | ⟪a.1,a.2⟫ = 0}) := by
  intro z hz
  have hh := hs z.1 (mem_sphere_zero_iff_norm.mp hz.1.1)
  have h₁ := (hh.fderiv_right (m:=1) le_rfl)
  have h₂ := (h₁.fderiv_right (m:=0) le_rfl)
  have ha := h₁.continuousAt.comp (x:=z) continuousAt_fst
  have hb := h₂.continuousAt.comp (x:=z) continuousAt_fst
  have hd := (((hb.clm_apply continuousAt_snd).clm_apply continuousAt_snd).sub
    (ha.clm_apply continuousAt_fst)).add (hh.continuousAt.comp continuousAt_fst)
  refine hd.continuousWithinAt.congr ?_ ?_
  · intro w hw
    have hw' := hs w.1 (mem_sphere_zero_iff_norm.mp hw.1.1)
    unfold radiiForm
    rw [Trace.arc_second hw',Trace.dir_pair hw']
    rfl
  unfold radiiForm
  rw [Trace.arc_second hh,Trace.dir_pair hh]
  rfl

theorem largestRadius_max (hn : 0 < n) (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 s x) :
    ∃ L, IsGreatest (largestRadius s '' sphere 0 1) L ∧
      ∀ x, ‖x‖ = 1 → ∀ u ∈ unitDirections x, radiiForm s s x u ≤ L := by
  let S := sphere (0:Ambient n) 1
  let K := (S ×ˢ S) ∩ {a : Ambient n × Ambient n | ⟪a.1,a.2⟫ = 0}
  let Q (z : Ambient n × Ambient n) := radiiForm s s z.1 z.2
  have hc : IsCompact K := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)
  obtain ⟨x,hx,_⟩ := sphere_max (f:=s) (fun u hu => (hs _ hu).continuousAt)
  obtain ⟨u,hu,ho⟩ := unitDirections_nonempty hn hx
  have hk : K.Nonempty := ⟨(x,u),⟨mem_sphere_zero_iff_norm.mpr hx,
    mem_sphere_zero_iff_norm.mpr hu⟩,ho⟩
  have hq : ContinuousOn Q K := radius_continuous hs
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn hk hq
  have hb (y : Ambient n) (hy : ‖y‖ = 1) (v : Ambient n) (hv : v ∈ unitDirections y) :
      radiiForm s s y v ≤ Q z :=
    hmax (a:=(y,v)) ⟨⟨mem_sphere_zero_iff_norm.mpr hy,mem_sphere_zero_iff_norm.mpr hv.1⟩,hv.2⟩
  have hl (y : Ambient n) (hy : y ∈ S) : largestRadius s y ≤ Q z := by
    have he := mem_sphere_zero_iff_norm.mp hy
    apply csSup_le ((unitDirections_nonempty hn he).image _)
    rintro _ ⟨v,hv,rfl⟩
    exact hb _ he _ hv
  refine ⟨Q z,⟨⟨z.1,hz.1.1,le_antisymm (hl _ hz.1.1) ?_⟩,?_⟩,hb⟩
  · have hm : BddAbove (radiiForm s s z.1 '' unitDirections z.1) := by
      refine ⟨Q z,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact hb _ (mem_sphere_zero_iff_norm.mp hz.1.1) _ hv
    exact le_csSup hm ⟨z.2,⟨mem_sphere_zero_iff_norm.mp hz.1.2,hz.2⟩,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hl y hy

/-- Lemma 2.1 for a positive even C² support function, with the three
extrema taken on the unit sphere. -/
theorem lemma_2_1 (hn : 0 < n) (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 s x)
    (hp : Positive s) (he : SymmetricData s)
    (hr : ∀ x, ‖x‖ = 1 → ∀ v ∈ unitDirections x, 0 ≤ radiiForm s s x v) :
    ∃ r R L, IsLeast (s '' sphere 0 1) r ∧ IsGreatest (s '' sphere 0 1) R ∧
      IsGreatest (largestRadius s '' sphere 0 1) L ∧
      (R/r ≤ Real.sqrt (n+1:ℝ) ∨ R^2/r ≤ ChouWang.constant n * L) := by
  have hc : ∀ x, ‖x‖ = 1 → ContinuousAt s x := fun x hx => (hs x hx).continuousAt
  obtain ⟨p,hp',hmin⟩ := sphere_min hc
  obtain ⟨q,hq,hmax⟩ := sphere_max hc
  obtain ⟨L,hL,hb⟩ := largestRadius_max hn hs
  have hτ : RadiusBounds s L := fun x v hx hv ht =>
    ⟨Trace.along_reg (hs _ hx) v,hr x hx v ⟨hv,ht⟩,hb x hx v ⟨hv,ht⟩⟩
  refine ⟨s p,s q,L,⟨mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hp'),?_⟩,
    ⟨mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hq),?_⟩,hL,
    ChouWang.lemma_2_1 hτ hc he hp' hq (hp _ hp') hmin hmax⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hmin y (mem_sphere_zero_iff_norm.mp hy)
  · rintro _ ⟨y,hy,rfl⟩
    exact hmax y (mem_sphere_zero_iff_norm.mp hy)

end PrescribedLp
