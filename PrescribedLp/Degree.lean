import PaperLib.Dynamics.FixedPoints.LinearizationIndex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The local degree in the proof of Theorem 1.1

We compute the Leray–Schauder index by a homotopy to the action on the
constant functions. In particular no estimate on the norm of the
resolvent on a complement of the constants is needed.
-/

noncomputable section

open Dynamics Metric Set Module

namespace PrescribedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E →L[ℝ] E} {e : E} {ρ : ℝ}

/-- The expanding line and the spectral gap on the quotient by that line. -/
structure ExpandingLine (A : E →L[ℝ] E) (e : E) (ρ : ℝ) : Prop where
  ne : e ≠ 0
  gt : 1 < ρ
  eigen : A e = ρ • e
  gap : ∀ (x : E) (a b : ℝ), 1 ≤ a → A x = a • x + b • e → ∃ d : ℝ, x = d • e

namespace ExpandingLine

variable (h : ExpandingLine A e ρ)
include h

theorem eigenvalue {x : E} (hx : x ≠ 0) {a : ℝ} (ha : 1 ≤ a) (hax : A x = a • x) :
    a = ρ := by
  obtain ⟨d, hd⟩ := h.gap x a 0 ha (by simpa using hax)
  apply smul_left_injective ℝ hx
  change a • x = ρ • x
  rw [← hax, hd, map_smul, h.eigen, smul_comm]

/-- Every generalized eigenvector for an eigenvalue at least one is constant. -/
theorem generalized_eigenspace {a : ℝ} (ha : 1 ≤ a) :
    End.genEigenspace (A : End ℝ E) a ⊤ ≤ ℝ ∙ e := by
  intro x hx
  obtain ⟨m, hle, hm⟩ := End.mem_genEigenspace.mp hx
  clear hx hle
  rw [LinearMap.mem_ker] at hm
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simpa using hm
    exact this.symm ▸ Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp] at hm
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (ih hm)
    change b • e = A x - a • x at hb
    obtain ⟨d, hd⟩ := h.gap x a b ha (by rw [hb]; abel)
    exact Submodule.mem_span_singleton.mpr ⟨d, hd.symm⟩

theorem multiplicity_one :
    finrank ℝ (End.genEigenspace (A : End ℝ E) ρ ⊤) = 1 := by
  have heq : End.genEigenspace (A : End ℝ E) ρ ⊤ = ℝ ∙ e := by
    refine le_antisymm (h.generalized_eigenspace h.gt.le) ?_
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    refine End.mem_genEigenspace.mpr ⟨1, le_top, ?_⟩
    rw [LinearMap.mem_ker, pow_one]
    exact sub_eq_zero.mpr h.eigen
  rw [heq, finrank_span_singleton h.ne]

theorem sub_injective : Function.Injective (fun x ↦ x - A x) := by
  apply (injective_sub_iff_forall_eq_zero A).mpr
  intro x hx
  by_contra hn
  exact h.gt.ne (h.eigenvalue hn le_rfl (by simpa using hx))

/-- The Fredholm alternative applied to the linearized fixed point equation. -/
theorem sub_bijective [CompleteSpace E] (hc : IsCompactOperator A) :
    Function.Bijective (fun x ↦ x - A x) := by
  have hr : (1 : ℝ) ∈ resolventSet ℝ A := by
    refine (hc.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left ?_
    intro h1
    obtain ⟨u, hu⟩ := h1.exists_hasEigenvector
    exact h.gt.ne (h.eigenvalue hu.2 le_rfl (End.mem_eigenspace_iff.mp hu.1))
  rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at hr
  exact hr

private theorem fixed_zero (P : E →L[ℝ] E) (hp : ∀ x, P x ∈ ℝ ∙ e)
    (hpe : P e = e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E}
    (hx : (1 - t) • A x + t • A (P x) = x) : x = 0 := by
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hp x)
  have hxspan : ∃ d : ℝ, x = d • e := by
    rw [← hu, map_smul, h.eigen] at hx
    rcases ht.2.eq_or_lt with he | hl
    · subst t
      simpa [smul_smul] using (show ∃ d : ℝ, x = d • e from
        ⟨u * ρ, by simpa [smul_smul] using hx.symm⟩)
    have ht' : 0 < 1 - t := sub_pos.mpr hl
    apply h.gap x (1 / (1 - t)) (-(t * (u * ρ)) / (1 - t))
    · exact (le_div_iff₀ ht').mpr (by linarith [ht.1])
    apply (smul_right_injective E ht'.ne')
    dsimp only
    rw [smul_add, smul_smul, smul_smul (1 - t) _ e, mul_div_cancel₀ _ ht'.ne',
      mul_div_cancel₀ _ ht'.ne', one_smul, neg_smul]
    rw [smul_smul u ρ, smul_smul t] at hx
    simpa only [sub_eq_add_neg] using eq_sub_of_add_eq hx
  obtain ⟨d, rfl⟩ := hxspan
  have hpx : P (d • e) = d • e := by rw [map_smul, hpe]
  have hfix : A (d • e) = d • e := by
    rw [hpx, ← add_smul, sub_add_cancel, one_smul] at hx
    exact hx
  exact (injective_sub_iff_forall_eq_zero A).mp h.sub_injective _ hfix

/-- Deform the derivative to its restriction to the expanding line.
This is the index computation with algebraic multiplicity one on p. 12. -/
theorem linear_index (hc : IsCompactOperator A) {r : ℝ} (hr : 0 < r) :
    leraySchauderIndex A (ball 0 r) = -1 := by
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ e (norm_ne_zero_iff.mpr h.ne)
  let P : E →L[ℝ] E := ‖e‖⁻¹ • ℓ.smulRight e
  have he : P e = e := by
    simp [P, hℓ, inv_smul_smul₀ (norm_ne_zero_iff.mpr h.ne)]
  have hp (x : E) : P x ∈ ℝ ∙ e := by
    apply Submodule.mem_span_singleton.mpr
    exact ⟨‖e‖⁻¹ * ℓ x, by simp [P, mul_smul]⟩
  have hfix (x : E) (hx : x ∈ ℝ ∙ e) : P x = x := by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, he]
  let B := A.comp P
  have hb : IsCompactOperator B := hc.comp_clm P
  let H : ℝ → E → E := fun t x ↦ (1-t) • A x + t • B x
  have hH : IsCompactAdmissibleHomotopyOn H (ball 0 r) := by
    refine ⟨isOpen_ball, by unfold H; fun_prop, ?_, ?_⟩
    · let F : ℝ × E × E → E := fun z ↦ (1-z.1) • z.2.1 + z.1 • z.2.2
      have hf : Continuous F := by unfold F; fun_prop
      have hck := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((hc.isCompact_closure_image_ball r).prod
        (hb.isCompact_closure_image_ball r))).image hf
      refine hck.of_isClosed_subset isClosed_closure (closure_minimal ?_ hck.isClosed)
      rintro _ ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩
      exact ⟨(t,A x,B x), ⟨ht, subset_closure ⟨x,hx,rfl⟩, subset_closure ⟨x,hx,rfl⟩⟩, rfl⟩
    · have hset : {x ∈ ball (0 : E) r | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} = {0} := by
        ext x
        constructor
        · rintro ⟨_, t, ht, hxt⟩
          exact h.fixed_zero P hp he ht hxt
        · rintro rfl
          exact ⟨mem_ball_self hr, 0, left_mem_Icc.mpr zero_le_one, by simp [H]⟩
      rw [hset]
      exact isCompact_singleton
  have hidx : leraySchauderIndex A (ball 0 r) = leraySchauderIndex B (ball 0 r) := by
    have H0 : H 0 = A := by funext x; simp [H]
    have H1 : H 1 = B := by funext x; simp [H]
    simpa only [H0, H1] using leraySchauderIndex_homotopy hH
  have hinj : Function.Injective (fun x ↦ x - B x) := by
    apply (injective_sub_iff_forall_eq_zero B).mpr
    intro x hx
    apply h.fixed_zero P hp he (right_mem_Icc.mpr zero_le_one)
    simpa [B] using hx
  have hres (x : E) (hx : x ∈ ℝ ∙ e) : B x = ρ • x := by
    rw [show B x = A (P x) from rfl, hfix x hx]
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, h.eigen, smul_comm]
  have hcomm : B.comp P = P.comp B := by
    apply ContinuousLinearMap.ext
    intro x
    have hbp : B (P x) = B x := by simp [B, hfix _ (hp x)]
    change B (P x) = P (B x)
    rw [← hbp, hres _ (hp _), map_smul, hfix _ (hp _)]
  have hrem : ‖B.comp (ContinuousLinearMap.id ℝ E - P)‖ < 1 := by
    have hb0 : B.comp (ContinuousLinearMap.id ℝ E - P) = 0 := by
      ext x
      simp [B, hfix _ (hp x)]
    simp [hb0]
  have hlin := (leraySchauderIndex_linear_of_projection
    (hb.isCompact_closure_image_closedBall 1) hinj P hp hfix hcomm hrem hr).2
  rw [hidx, hlin]
  have hdet (hmem : ∀ x ∈ ℝ ∙ e, B x ∈ ℝ ∙ e) :
      LinearMap.det (LinearMap.id -
        (B : E →ₗ[ℝ] E).restrict (p := ℝ ∙ e) (q := ℝ ∙ e) hmem) = 1 - ρ := by
    have hrank : LinearMap.id - (B : E →ₗ[ℝ] E).restrict
        (p := ℝ ∙ e) (q := ℝ ∙ e) hmem = (1-ρ) • LinearMap.id := by
      ext x
      change x.val - B x.val = (1-ρ) • x.val
      rw [hres x x.property, sub_smul, one_smul]
    rw [hrank, LinearMap.det_smul, finrank_span_singleton h.ne, pow_one,
      LinearMap.det_id, mul_one]
  rw [hdet, sign_neg (sub_neg.mpr h.gt)]
  rfl

end ExpandingLine

omit [NormedSpace ℝ E] in
/-- A compact homotopy with a uniform a priori bound on all fixed points
is admissible on a sufficiently large ball in the ambient Banach space. -/
theorem admissible_of_apriori {H : ℝ → E → E} {R : ℝ}
    (hc : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 R))
    (hk : IsCompact (closure ((Function.uncurry H) '' (Icc (0 : ℝ) 1 ×ˢ closedBall 0 R))))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = x → ‖x‖ < R) :
    IsCompactAdmissibleHomotopyOn H (ball 0 R) := by
  have hi : Icc (0 : ℝ) 1 ×ˢ ball (0 : E) R ⊆ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R :=
    Set.prod_mono Subset.rfl ball_subset_closedBall
  refine ⟨isOpen_ball, hc.mono hi,
    hk.of_isClosed_subset isClosed_closure (closure_mono (image_mono hi)), ?_⟩
  let S := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R
  let Z := S ∩ (fun p : ℝ × E ↦ H p.1 p.2 - p.2) ⁻¹' {0}
  have hz : IsClosed Z :=
    (hc.sub continuous_snd.continuousOn).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_closedBall) isClosed_singleton
  have hzk : IsCompact Z := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hk).of_isClosed_subset hz ?_
    rintro ⟨t,x⟩ ⟨h, hx⟩
    change H t x - x = 0 at hx
    exact ⟨h.1, subset_closure ⟨(t,x), h, sub_eq_zero.mp hx⟩⟩
  have hz' : {x ∈ ball (0 : E) R | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} = Prod.snd '' Z := by
    ext x
    constructor
    · rintro ⟨hx, t, ht, he⟩
      exact ⟨(t,x), ⟨⟨ht,ball_subset_closedBall hx⟩, sub_eq_zero.mpr he⟩, rfl⟩
    · rintro ⟨⟨t,y⟩, ⟨⟨ht, _⟩, he⟩, rfl⟩
      change H t y - y = 0 at he
      have hy := sub_eq_zero.mp he
      exact ⟨mem_ball_zero_iff.mpr (hb _ ht _ hy), t, ht, hy⟩
  rw [hz']
  exact hzk.image continuous_snd

/-- The nondegeneracy and multiplicity computation in the proof on p. 12. -/
theorem ExpandingLine.nondegenerate [CompleteSpace E] {G : E → E} {r : ℝ}
    (h : ExpandingLine A e ρ) (hr : 0 < r)
    (hc : IsCompact (closure (G '' ball (0:E) r))) (hd : HasFDerivAt G A 0) :
    Function.Bijective (fun x => x - A x) ∧
      1 < ρ ∧ finrank ℝ (End.genEigenspace (A : End ℝ E) ρ ⊤) = 1 ∧
        ∀ x ≠ 0, ∀ a : ℝ, 1 ≤ a → A x = a • x → a = ρ := by
  have hc' := isCompact_closure_fderiv_image_of_isCompact hr hc hd
  have hk : IsCompactOperator A :=
    (isCompactOperator_iff_image_closedBall_subset_compact A.toLinearMap zero_lt_one).mpr
      ⟨_,hc',subset_closure⟩
  exact ⟨h.sub_bijective hk,h.gt,h.multiplicity_one,fun _ hx _ ha hb => h.eigenvalue hx ha hb⟩

end PrescribedLp
