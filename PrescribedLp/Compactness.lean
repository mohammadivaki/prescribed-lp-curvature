import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness on a closed annulus -/

open Filter Topology Set BoundedContinuousFunction
noncomputable section
namespace PrescribedLp

variable {E Y : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] {K : Set E} {F : ℕ → E → Y}

def Controlled (K : Set E) (F : ℕ → E → Y) : Prop :=
  Equicontinuous (fun j => K.domRestrict (F j)) ∧ ∃ M, ∀ j x, x ∈ K → ‖F j x‖ ≤ M

theorem Controlled.comp (h : Controlled K F) (w : ℕ → ℕ) : Controlled K (F ∘ w) :=
  ⟨h.1.comp w, let ⟨B,hB⟩ := h.2; ⟨B,fun j => hB (w j)⟩⟩

theorem Controlled.subsequence [ProperSpace Y] (h : Controlled K F) (hc : IsCompact K) :
    ∃ (g : E → Y) (w : ℕ → ℕ), StrictMono w ∧ TendstoUniformlyOn (F ∘ w) g atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let u (j : ℕ) : K →ᵇ Y := mkOfCompact ⟨_,h.1.continuous j⟩
  let J := range u
  obtain ⟨M,hM⟩ := h.2
  have he : Equicontinuous (fun f : J => (f.val : K → Y)) := by
    choose i hi using fun f : J => (show ∃ j, u j = f.val from f.prop)
    have heq : (fun f : J => (f.val : K → Y)) = fun f => K.domRestrict (F (i f)) := by
      funext f
      rw [← hi f]
      rfl
    rw [heq]
    exact h.1.comp i
  have hK : IsCompact (closure J) := arzela_ascoli (Metric.closedBall 0 M)
    (isCompact_closedBall _ _) J (by
      rintro _ x ⟨j,rfl⟩
      exact mem_closedBall_zero_iff.mpr (hM j x x.prop)) he
  obtain ⟨a, _, w, hw, hlim⟩ := hK.tendsto_subseq
    (x := u) fun j => subset_closure (mem_range_self j)
  let g (x : E) := if hx : x ∈ K then a ⟨x,hx⟩ else 0
  refine ⟨g,w,hw,tendstoUniformlyOn_iff_restrict.mpr ?_⟩
  have hg : K.domRestrict g = (a : K → Y) := by
    funext x
    simp [g]
  rw [hg]
  exact tendsto_iff_tendstoUniformly.mp hlim

omit [NormedAddCommGroup E] in
theorem subseq_uniform {g : E → Y} {w : ℕ → ℕ}
    (h : TendstoUniformlyOn F g atTop K) (hw : StrictMono w) :
    TendstoUniformlyOn (F ∘ w) g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  exact fun ε hε => hw.tendsto_atTop.eventually (h ε hε)

variable [NormedSpace ℝ E] [NormedSpace ℝ Y] {U : Set E}

def D (F : ℕ → E → Y) (j : ℕ) := fderiv ℝ (F j)

theorem fderiv_uniform {g : E → Y} {g' : E → E →L[ℝ] Y}
    (ho : IsOpen U) (hf : ∀ j x, x ∈ U → DifferentiableAt ℝ (F j) x)
    (h : TendstoUniformlyOn F g atTop U) (hd : TendstoUniformlyOn (D F) g' atTop U) :
    DifferentiableOn ℝ g U ∧ TendstoUniformlyOn (D F) (fderiv ℝ g) atTop U := by
  have he (x : E) (hx : x ∈ U) : HasFDerivAt g (g' x) x :=
    hasFDerivAt_of_tendstoUniformlyOn ho hd
      (fun j y hy => (hf j y hy).hasFDerivAt) (fun _ hy => h.tendsto_at hy) hx
  refine ⟨fun x hx => (he x hx).differentiableAt.differentiableWithinAt,?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hd ⊢
  intro ε hε
  filter_upwards [hd ε hε] with j hj
  intro x hx
  rw [(he x hx).fderiv]
  exact hj x hx

theorem limit_c2 {g : E → Y} {g' : E → E →L[ℝ] Y} {g'' : E → E →L[ℝ] E →L[ℝ] Y}
    (ho : IsOpen U) (hf : ∀ j x, x ∈ U → ContDiffAt ℝ 2 (F j) x)
    (h : TendstoUniformlyOn F g atTop U)
    (hd : TendstoUniformlyOn (D F) g' atTop U)
    (hdd : TendstoUniformlyOn (D (D F)) g'' atTop U) :
    ContDiffOn ℝ 2 g U ∧ TendstoUniformlyOn (D F) (fderiv ℝ g) atTop U ∧
      TendstoUniformlyOn (D (D F)) (fderiv ℝ (fderiv ℝ g)) atTop U := by
  have hd' (j : ℕ) (x : E) (hx : x ∈ U) : ContDiffAt ℝ 1 (D F j) x :=
    (hf j x hx).fderiv_right (by norm_num)
  obtain ⟨h₁,h₁'⟩ := fderiv_uniform ho
    (fun j x hx => (hf j x hx).differentiableAt (by simp)) h hd
  obtain ⟨h₂,h₂'⟩ := fderiv_uniform ho
    (fun j x hx => (hd' j x hx).differentiableAt one_ne_zero) h₁' hdd
  refine ⟨?_,h₁',h₂'⟩
  have hc := h₂'.continuousOn (Eventually.frequently (Eventually.of_forall
    fun j x hx => ((hd' j x hx).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt))
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨h₁,by simp,?_⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨h₂,by simp,contDiffOn_zero.mpr hc⟩

/-- Arzelà–Ascoli applied successively to the function, its first derivative
and its Hessian. -/
theorem c2_subsequence [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (hc : IsCompact K) (ho : IsOpen U) (hu : U ⊆ K)
    (hf : ∀ j x, x ∈ U → ContDiffAt ℝ 2 (F j) x)
    (h₀ : Controlled K F) (h₁ : Controlled K (D F)) (h₂ : Controlled K (D (D F))) :
    ∃ (g : E → Y) (w : ℕ → ℕ), StrictMono w ∧ ContDiffOn ℝ 2 g U ∧
      TendstoUniformlyOn (F ∘ w) g atTop U ∧
      TendstoUniformlyOn (D F ∘ w) (fderiv ℝ g) atTop U ∧
      TendstoUniformlyOn (D (D F) ∘ w) (fderiv ℝ (fderiv ℝ g)) atTop U := by
  obtain ⟨g,i,hi,hg⟩ := h₀.subsequence hc
  obtain ⟨g',j,hj,hg'⟩ := (h₁.comp i).subsequence hc
  obtain ⟨g'',l,hl,hg''⟩ := (h₂.comp (i ∘ j)).subsequence hc
  let w := i ∘ j ∘ l
  have H : TendstoUniformlyOn (F ∘ w) g atTop U := (subseq_uniform hg (hj.comp hl)).mono hu
  have H' : TendstoUniformlyOn (D (F ∘ w)) g' atTop U := (subseq_uniform hg' hl).mono hu
  have H'' : TendstoUniformlyOn (D (D (F ∘ w))) g'' atTop U := hg''.mono hu
  obtain ⟨h,h₁',h₂'⟩ := limit_c2 ho (fun i => hf (w i)) H H' H''
  exact ⟨g,w,hi.comp (hj.comp hl),h,H,h₁',h₂'⟩

end PrescribedLp
