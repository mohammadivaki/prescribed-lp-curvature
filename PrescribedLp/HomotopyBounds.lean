import PrescribedLp.AuxiliaryEstimate
import PrescribedLp.TraceEstimate
import PrescribedLp.Blend

/-! # Uniform estimates along the two homotopies on pp. 10–11 -/

open Metric Set
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open Trace PrescribedLp.Gradient

variable {n k : ℕ} {f v s : Ambient n → ℝ} {p q : ℝ} {G : ℝ → Ambient n → ℝ}

def SmoothFamily (G : ℝ → Ambient n → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 (Function.uncurry G) (t,x)

def FamilyBounds (G : ℝ → Ambient n → ℝ) (m M : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = 1 →
    m ≤ G t x ∧ G t x ≤ M ∧ ‖sphericalGradient (G t) x‖ ≤ M ∧
    ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 →
      |first (G t) x u| ≤ M ∧ |second (G t) x u| ≤ M

theorem SmoothFamily.at_param (h : SmoothFamily G) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : Ambient n} (hx : ‖x‖ = 1) : ContDiffAt ℝ 2 (G t) x :=
  (h t ht x hx).comp (f := fun z => (t,z)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem SmoothFamily.derivatives (h : SmoothFamily G)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : Ambient n} (hx : ‖x‖ = 1) :
    ContDiffAt ℝ 1 (fun z : ℝ × Ambient n => fderiv ℝ (G z.1) z.2) (t,x) ∧
    ContDiffAt ℝ 0 (fun z : ℝ × Ambient n => fderiv ℝ (fderiv ℝ (G z.1)) z.2) (t,x) := by
  have hd : ContDiffAt ℝ 1 (Function.uncurry (fun r => fderiv ℝ (G r))) (t,x) := by
    apply ContDiffAt.fderiv (f := fun z : ℝ × Ambient n => G z.1)
      (g := fun z => z.2) _ contDiffAt_snd (show (1:WithTop ℕ∞) + 1 ≤ 2 by norm_num)
    exact (h t ht x hx).comp (f := fun z : (ℝ × Ambient n) × Ambient n => (z.1.1,z.2))
      ((t,x),x) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  refine ⟨hd, ?_⟩
  apply ContDiffAt.fderiv (f := fun z : ℝ × Ambient n => fderiv ℝ (G z.1))
    (g := fun z => z.2) _ contDiffAt_snd (show (0:WithTop ℕ∞) + 1 ≤ 1 by norm_num)
  exact hd.comp (f := fun z : (ℝ × Ambient n) × Ambient n => (z.1.1,z.2))
    ((t,x),x) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

set_option maxHeartbeats 420000 in
private theorem d1_bound (h : SmoothFamily G) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = 1 → ∀ u, ‖u‖ = 1 →
      |fderiv ℝ (G t) x u| ≤ B := by
  let S := sphere (0 : Ambient n) 1
  let K := (Icc (0:ℝ) 1 ×ˢ S) ×ˢ S
  have hc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_sphere _ _)).prod (isCompact_sphere _ _)
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  have he : e ∈ S := by simp [S,e]
  let B (z : (ℝ × Ambient n) × Ambient n) :=
    |fderiv ℝ (G z.1.1) z.1.2 z.2|
  have hb : ContinuousOn B K := by
    intro z hz
    have hx : ‖z.1.2‖ = 1 := by simpa [S,mem_sphere] using hz.1.2
    have hd := (h.derivatives hz.1.1 hx).1
    have h₀ := hd.comp (f := Prod.fst) z contDiffAt_fst
    exact (h₀.clm_apply contDiffAt_snd).continuousAt.abs.continuousWithinAt
  obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn
    ⟨((0,e),e),⟨left_mem_Icc.mpr zero_le_one,he⟩,he⟩ hb
  refine ⟨B z,abs_nonneg _, fun t ht x hx u hu => ?_⟩
  exact hz (a := ((t,x),u)) ⟨⟨ht,by simp [S,hx]⟩,by simp [S,hu]⟩

set_option maxHeartbeats 420000 in
private theorem d2_bound (h : SmoothFamily G) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = 1 → ∀ u, ‖u‖ = 1 →
      |fderiv ℝ (fderiv ℝ (G t)) x u u| ≤ B := by
  let S := sphere (0 : Ambient n) 1
  let K := (Icc (0:ℝ) 1 ×ˢ S) ×ˢ S
  have hc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_sphere _ _)).prod (isCompact_sphere _ _)
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  have he : e ∈ S := by simp [S,e]
  let B (z : (ℝ × Ambient n) × Ambient n) :=
    |fderiv ℝ (fderiv ℝ (G z.1.1)) z.1.2 z.2 z.2|
  have hb : ContinuousOn B K := by
    intro z hz
    have hx : ‖z.1.2‖ = 1 := by simpa [S,mem_sphere] using hz.1.2
    have hd := (h.derivatives hz.1.1 hx).2
    have h₀ := hd.comp (f := Prod.fst) z contDiffAt_fst
    exact ((h₀.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).continuousAt.abs.continuousWithinAt
  obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn
    ⟨((0,e),e),⟨left_mem_Icc.mpr zero_le_one,he⟩,he⟩ hb
  refine ⟨B z,abs_nonneg _, fun t ht x hx u hu => ?_⟩
  exact hz (a := ((t,x),u)) ⟨⟨ht,by simp [S,hx]⟩,by simp [S,hu]⟩

set_option maxHeartbeats 420000 in
theorem SmoothFamily.bounds (h : SmoothFamily G)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, Positive (G t)) :
    ∃ m M, 0 < m ∧ 0 < M ∧ FamilyBounds G m M := by
  let K := Icc (0:ℝ) 1 ×ˢ sphere (0 : Ambient n) 1
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have he : K.Nonempty :=
    ⟨(0, EuclideanSpace.basisFun (Fin (n+1)) ℝ 0), left_mem_Icc.mpr zero_le_one,
      by simp⟩
  obtain ⟨D,hD,hbound⟩ := d2_bound h
  obtain ⟨L,hL,hfirst⟩ := d1_bound h
  let B (z : ℝ × Ambient n) := G z.1 z.2 + L + D
  have hb : ContinuousOn B K := by
    intro z hz
    have hx : ‖z.2‖ = 1 := by simpa [mem_sphere] using hz.2
    have h₀ : ContinuousAt (fun z : ℝ × Ambient n => G z.1 z.2) z :=
      (h _ hz.1 _ hx).continuousAt
    exact ((h₀.add continuousAt_const).add continuousAt_const).continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn he
    (f := Function.uncurry G) fun y hy =>
      (h _ hy.1 _ (by simpa [mem_sphere] using hy.2)).continuousAt.continuousWithinAt
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn he hb
  have hpos := hp _ hz.1 _ (by simpa [mem_sphere] using hz.2)
  have hpos' := hp _ hw.1 _ (by simpa [mem_sphere] using hw.2)
  refine ⟨G z.1 z.2, B w, hpos, by unfold B; positivity, ?_⟩
  intro t ht x hx
  have hmem : (t,x) ∈ K := ⟨ht,by simp [hx]⟩
  have hB : G t x + L + D ≤ B w := hmax hmem
  have hp' := hp _ ht _ hx
  have hd : L ≤ B w := by linarith only [hD,hp',hB]
  have hgrad : ‖sphericalGradient (G t) x‖ ≤ L := by
    let y := sphericalGradient (G t) x
    by_cases hz : y = 0
    · change ‖y‖ ≤ L
      rwa [hz,norm_zero]
    have hn := norm_pos_iff.mpr hz
    have he := hfirst t ht x hx _ (norm_smul_inv_norm (𝕜 := ℝ) hz)
    unfold y at he
    rw [map_smul, smul_eq_mul, ← sphericalGradient_pair _ (sphericalGradient_tangent _ hx),
      real_inner_self_eq_norm_sq, sq] at he
    change |‖y‖⁻¹ * (‖y‖ * ‖y‖)| ≤ L at he
    rw [inv_mul_cancel_left₀ hn.ne',abs_norm] at he
    exact he
  refine ⟨hmin hmem, by linarith only [hL,hD,hB], hgrad.trans hd, ?_⟩
  intro u hu _
  have hs := h.at_param ht hx
  constructor
  · rw [first, (along_arc (hs.differentiableAt (by simp)) u).deriv]
    exact (hfirst t ht _ hx _ hu).trans hd
  · rw [second, arc_second hs, dir_pair hs, dir]
    exact (abs_sub _ _).trans ((add_le_add (hbound _ ht _ hx _ hu) (hfirst t ht _ hx _ hx)).trans
      (by linarith only [hp',hB]))

theorem FamilyBounds.quotients {m M : ℝ} (h : FamilyBounds G m M) (hm : 0 < m)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : DataBound (G t) (M/m) := by
  intro x hx u hu hxu
  obtain ⟨hl,_,_,hd⟩ := h t ht x hx
  have hp := hm.trans_le hl
  obtain ⟨h₁,h₂⟩ := hd u hu hxu
  have hq (z : ℝ) (hz : |z| ≤ M) : |z / G t x| ≤ M/m := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div₀ ((abs_nonneg _).trans hz) hz hm hl
  exact ⟨hq _ h₁,(abs_le.mp (hq _ h₂)).1⟩

theorem smooth_blend (hf : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) : SmoothFamily (blend f) := by
  intro t _ x hx
  exact (contDiffAt_fst.mul ((hf x hx).comp (t,x) contDiffAt_snd)).add
    (contDiffAt_const.sub contDiffAt_fst)

/-- The bounds of Proposition 3.1 and Corollary 3.2 hold with one constant
for all the solutions along the path (3.3). -/
theorem eq_3_3_uniform (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (hv : Positive v) (hf : Positive f)
    (hv2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 v x) (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) :
    ∃ A, 0 < A ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ s,
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) →
      Auxiliary k q (blend v t) (blend f t) s → AuxiliaryEstimates (blend v t) s A := by
  have hV := smooth_blend hv2
  have hF := smooth_blend hf2
  have hG : SmoothFamily (fun t x => blend f t x / blend v t x) :=
    fun t ht x hx => (hF t ht x hx).div (hV t ht x hx) (blend_pos hv ht _ hx).ne'
  obtain ⟨a,b,ha,hb,hvB⟩ := hV.bounds fun _ ht => blend_pos hv ht
  obtain ⟨d,D,hd,hD,hfB⟩ := hF.bounds fun _ ht => blend_pos hf ht
  obtain ⟨m,M,hm,hM,hgB⟩ := hG.bounds fun _ ht _ hx =>
    div_pos (blend_pos hf ht _ hx) (blend_pos hv ht _ hx)
  obtain ⟨A,hA,haux⟩ := auxiliary_uniform n ha hb hd hD (div_pos hM hm).le b
  refine ⟨A,hA,fun t ht s hs h => haux k hk0 hk q hq _ _ _
    (fun x hx => ⟨(hvB _ ht _ hx).1,(hvB _ ht _ hx).2.1⟩)
    (fun x hx => ⟨(hfB _ ht _ hx).1,(hfB _ ht _ hx).2.1⟩)
    (fun _ hx => hV.at_param ht hx) (fun _ hx => hF.at_param ht hx)
    (hgB.quotients hm ht) ?_ hs h⟩
  exact fun x hx u hu hxu => (le_abs_self _).trans ((hvB _ ht _ hx).2.2.2 _ hu hxu).2

/-- Datum in the original normalization at parameter t in the degree homotopy. -/
def pathDatum (k : ℕ) (f : Ambient n → ℝ) (t : ℝ) (x : Ambient n) :=
  blend (rootDatum k f) t x ^ k / (n.choose k : ℝ)

theorem pathDatum_positive (hk : k ≤ n) (hf : Positive f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Positive (pathDatum k f t) :=
  fun _ hx => div_pos (pow_pos (blend_pos (rootDatum_positive hk hf) ht _ hx) k) (choose_pos hk)

theorem pathDatum_smooth (hk : k ≤ n) (hf : Positive f)
    (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) : SmoothFamily (pathDatum k f) :=
  fun t ht x hx =>
    (((smooth_blend (fun _ hy => datum_reg hk hf (hf2 _ hy) hy)) t ht x hx).pow k).div_const _

theorem pathDatum_root (hk0 : k ≠ 0) (hk : k ≤ n) (hf : Positive f)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : Ambient n} (hx : ‖x‖ = 1) :
    rootDatum k (pathDatum k f t) x = blend (rootDatum k f) t x := by
  rw [rootDatum,pathDatum,mul_div_cancel₀ _ (choose_pos hk).ne',
    Real.pow_rpow_inv_natCast (blend_pos (rootDatum_positive hk hf) ht _ hx).le hk0]

theorem fixed_point_uniform (hk0 : 0 < k) (hk : k ≤ n) (hp : 1 < p) (hpp : p < k + 1)
    (hf : Positive f) (hf2 : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x) :
    ∃ A, 0 < A ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ s,
      (∀ y, ‖y‖ = 1 → ContDiffAt ℝ 4 s y) →
      SymmetricData s → Auxiliary k (exponent k p) s (blend (rootDatum k f) t) s →
      Estimates s A := by
  have hc := pathDatum_smooth hk hf hf2
  obtain ⟨m,M,hm,hM,hB⟩ := hc.bounds fun _ ht => pathDatum_positive hk hf ht
  obtain ⟨A,hA,hE⟩ := proposition_2_3_uniform hk0 hk hp hpp hm hM
  refine ⟨A,hA,fun t ht s hs he ha => hE (pathDatum k f t) s ?_
    (fun _ hx => hc.at_param ht hx) hs ?_⟩
  · intro y hy
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB _ ht _ hy
    exact ⟨h₁,h₂,h₃,fun u hu htu => (h₄ u hu htu).2⟩
  apply (prescribed_iff_auxiliary hk0.ne' hk (pathDatum_positive hk hf ht) he).mpr
  refine ⟨ha.1,ha.2.1,fun y hy => ?_⟩
  rw [pathDatum_root hk0.ne' hk hf ht hy]
  exact ha.2.2 y hy

end PrescribedLp
