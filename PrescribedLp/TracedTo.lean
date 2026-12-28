import PrescribedLp.Traced

/-! # The chain rule for families of derivatives in the uniform norm -/
open Filter Metric Set Topology
open scoped ContDiff
noncomputable section
namespace PrescribedLp.Spherical

variable {E Y Z K V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace K] [CompactSpace K] {z : Z} {j : K → E} {r : ℕ}
    {f : Z → E → Y} {g : Z → E → V}

set_option maxHeartbeats 650000

def TracedTo (j : K → E) (z : Z) (r : ℕ) {R : Type} [NormedAddCommGroup R]
    [NormedSpace ℝ R] (f : Z → E → R) : Prop :=
  match r with
  | 0 => Traced j f z
  | m + 1 => Traced j f z ∧
      (∀ᶠ u in 𝓝 z, ∀ p, ∀ᶠ x in 𝓝 (j p), DifferentiableAt ℝ (f u) x) ∧
      TracedTo j z m (fun u => fderiv ℝ (f u))

namespace TracedTo

omit [CompactSpace K] in
theorem head (h : TracedTo j z r f) : Traced j f z := by
  cases r
  · exact h
  · exact h.1

omit [CompactSpace K] in
theorem lower (h : TracedTo j z (r+1) f) : TracedTo j z r f := by
  induction r generalizing Y with
  | zero => exact h.1
  | succ r ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

omit [CompactSpace K] in
theorem congr (h : TracedTo j z r f) {f' : Z → E → Y}
    (he : ∀ᶠ u in 𝓝 z, ∀ p, f u =ᶠ[𝓝 (j p)] f' u) :
    TracedTo j z r f' := by
  have hh := h.head.congr (f':=f') (he.mono fun _ hu p => (hu p).eq_of_nhds)
  induction r generalizing Y with
  | zero => exact hh
  | succ r ih =>
    refine ⟨hh,?_,?_⟩
    · filter_upwards [h.2.1,he] with u hu he' p
      filter_upwards [hu p,(he' p).eventually_nhds] with x hx hx'
      exact hx.congr_of_eventuallyEq (EventuallyEq.symm hx')
    · have h' : ∀ᶠ u in 𝓝 z, ∀ p, fderiv ℝ (f u) =ᶠ[𝓝 (j p)] fderiv ℝ (f' u) :=
        he.mono fun _ hu p => (hu p).fderiv
      exact ih h.2.2 h' (h.2.2.head.congr (h'.mono fun _ hu p => (hu p).eq_of_nhds))

private def Stable (j : K → E) (z : Z) (r : ℕ) :=
  ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {u : Z → E → A} {φ : A → B},
    TracedTo j z r u → (∀ p, ContDiffAt ℝ ((r:WithTop ℕ∞)+1) φ (u z (j p))) →
      TracedTo j z r (fun w => φ ∘ u w)

private theorem pair (hp : ∀ k < r, Stable j z k)
    (hf : TracedTo j z r f) (hg : TracedTo j z r g) :
    TracedTo j z r (fun u x => (f u x,g u x)) := by
  induction r generalizing Y V with
  | zero => exact hf.head.prod hg.head
  | succ r ih =>
    refine ⟨hf.1.prod hg.1,?_,?_⟩
    · filter_upwards [hf.2.1,hg.2.1] with u hu hv p
      exact ((hu p).and (hv p)).mono fun _ hx => hx.1.prodMk hx.2
    · let P : ((E →L[ℝ] Y) × (E →L[ℝ] V)) ≃L[ℝ] E →L[ℝ] (Y × V) :=
        ContinuousLinearMap.prodL ℝ
      have hh := ih (fun k hk => hp k (by omega)) hf.2.2 hg.2.2
      apply (hp r (by omega) (φ:=P) hh (fun _ => P.contDiff.contDiffAt)).congr
      filter_upwards [hf.2.1,hg.2.1] with u hu hv p
      filter_upwards [hu p,hv p] with x hx hy
      exact (hx.hasFDerivAt.prodMk hy.hasFDerivAt).fderiv.symm

private theorem stable (j : K → E) (z : Z) (r : ℕ) : Stable j z r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A B _ _ _ _ u φ h hφ
    have hh := h.head.post (φ:=φ) (fun p => (hφ p).of_le (by simp))
    cases r with
    | zero => exact hh
    | succ r =>
      let U := interior {y | ContDiffAt ℝ (↑(r+1:ℕ)+1) φ y}
      have hm (p : K) : u z (j p) ∈ U :=
        mem_interior_iff_mem_nhds.mpr ((hφ p).eventually (by simp))
      have hn := h.head.near isOpen_interior hm
      have hd : ∀ᶠ w in 𝓝 z, ∀ p, ∀ᶠ x in 𝓝 (j p),
          DifferentiableAt ℝ (u w) x ∧ DifferentiableAt ℝ φ (u w x) := by
        filter_upwards [hn,h.2.1] with w hw hu p
        filter_upwards [hu p,(hu p).self_of_nhds.continuousAt.eventually
          (isOpen_interior.eventually_mem (hw p))] with x hx hx'
        exact ⟨hx,(show ContDiffAt ℝ (↑(r+1:ℕ)+1) φ _ from
          interior_subset hx').differentiableAt (by simp)⟩
      refine ⟨hh,hd.mono (fun _ hw p => (hw p).mono fun _ hx => hx.2.comp _ hx.1),?_⟩
      let P (a : A × (E →L[ℝ] A)) := (fderiv ℝ φ a.1) ∘L a.2
      have hu := pair (fun k hk => ih k (by omega)) h.lower h.2.2
      have hp (p : K) : ContDiffAt ℝ ((r:WithTop ℕ∞)+1) P
          (u z (j p),fderiv ℝ (u z) (j p)) := by
        have h₁ := (hφ p).fderiv_right (m:=↑r+1) (by simp)
        exact (h₁.comp (f:=Prod.fst) (u z (j p),fderiv ℝ (u z) (j p)) contDiffAt_fst).clm_comp contDiffAt_snd
      apply (ih r (by omega) hu hp).congr
      filter_upwards [hd] with w hw p
      exact (hw p).mono fun _ hx => (fderiv_comp _ hx.2 hx.1).symm

theorem post (hf : TracedTo j z r f) {φ : Y → V}
    (hφ : ∀ p, ContDiffAt ℝ ((r:WithTop ℕ∞)+1) φ (f z (j p))) :
    TracedTo j z r (fun w => φ ∘ f w) := stable j z r hf hφ

end TracedTo

end PrescribedLp.Spherical
