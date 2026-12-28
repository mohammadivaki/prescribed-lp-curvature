import PrescribedLp.EKApplications
import PrescribedLp.HolderRepresentation

/-! # Closedness for the auxiliary equation -/

open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical

variable {n k : ℕ} {q A m M : ℝ} {β : ℝ≥0} {v g s : Ambient n → ℝ}

variable {V G S : ℕ → Ambient n → ℝ}

def Pointwise (S : ℕ → Ambient n → ℝ) (s : Ambient n → ℝ) :=
  ∀ x, ‖x‖ = 1 → Tendsto (fun j => S j x) atTop (𝓝 (s x))

theorem JetLimit.shifted_radii (h : JetLimit S s) (hV : Pointwise V v)
    {x : Ambient n} (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 2 s x)
    (hS : ∀ j, ContDiffAt ℝ 2 (S j) x)
    {r : ℕ → Fin n → ℝ} {a : Fin n → ℝ}
    (hr : ∀ j, HasRadii x (radiiForm (S j) (V j) x) (r j))
    (ha : HasRadii x (radiiForm s v x) a) (i : Fin n) :
    Tendsto (fun j => r j i) atTop (𝓝 (a i)) := by
  have ht := h.radii hx hs hS (fun j => (hr j).translate (S j)) (ha.translate s) i
  simpa only [add_sub_cancel_right] using ht.sub (((h x hx).1).sub (hV x hx))

theorem auxiliary_limit (hk : k ≤ n) (hA : 0 < A)
    (he : ∀ j, AuxiliaryEstimates (V j) (S j) A)
    (h : ∀ j, Auxiliary k q (V j) (G j) (S j))
    (hv : Positive v) (hV : Pointwise V v) (hG : Pointwise G g)
    (hS : ∀ j, Smooth 2 (S j)) (hs : Smooth 2 s) (hlim : JetLimit S s) :
    Auxiliary k q v g s := by
  have hp : Positive s := fun x hx => (one_div_pos.mpr hA).trans_le
    (ge_of_tendsto (hlim x hx).1 (Eventually.of_forall fun j => (he j x hx).1))
  refine ⟨regular_of_contDiffAt hs,hp,?_⟩
  intro x hx
  let z : RoundSphere n := ⟨x,by simp [hx]⟩
  obtain ⟨a,ha,_⟩ := hasRadii_trace (p:=z) (hs x hx)
  let b := fun i => a i + (v x - (0 : Ambient n → ℝ) x)
  have hb : HasRadii x (radiiForm s v x) b := ha.translate v
  choose r hr _ hEq using fun j => (h j).2.2 _ hx
  have hl := hlim.shifted_radii hV hx (hs x hx) (fun j => hS j x hx) hr hb
  have hpos (i : Fin n) : 0 < b i := (one_div_pos.mpr hA).trans_le
    (ge_of_tendsto (hl i) (Eventually.of_forall fun j =>
      (HasRadii.const hx (1/A)).mono (hr j)
        (fun y hy ho => ((he j x hx).2.2 y hy ho).2.2.1) i))
  refine ⟨b,hb,hpos,?_⟩
  have hc := curvature_pos hk hpos
  have hd := (tendsto_const_nhds (x:=(n.choose k:ℝ))).div (curvature_tendsto k hpos hl) hc.ne'
  have h₁ := hd.rpow_const (p:=(k:ℝ)⁻¹) (Or.inl (div_pos (choose_pos hk) hc).ne')
  have h₂ := (((hlim x hx).1.rpow_const (p:=q) (Or.inl (hp x hx).ne')).mul
    (hG x hx)).div (hV x hx) (hv x hx).ne'
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun j => (hEq j).symm))

theorem AuxiliaryEstimates.extend (h : AuxiliaryEstimates v s A) :
    AuxiliaryEstimates v (Gradient.extend s) A := by
  intro x hx
  rw [extend_eq _ hx]
  obtain ⟨hl,hu,hh⟩ := h x hx
  refine ⟨hl,hu,fun y hy ho => ?_⟩
  simpa only [Trace.first,Trace.second,radiiForm,extend_arc s hx hy ho] using hh y hy ho

/-- Selection applies to the homotopy (3.3) and to its fixed points. -/
theorem auxiliary_selection (hk0 : 0 < k) (hk : k ≤ n) (hm : 0 < m) (hM : 0 < M) (hA : 0 < A)
    (hV : ∀ j, Field (V j) m M) (hG : ∀ j, Field (G j) m M) (hS : ∀ j, Smooth 4 (S j))
    (hs : ∀ j, Auxiliary k q (V j) (G j) (S j))
    (he : ∀ j, AuxiliaryEstimates (V j) (S j) A) :
    ∃ (s : Ambient n → ℝ) (w : ℕ → ℕ) (γ : ℝ≥0), StrictMono w ∧ 0 < γ ∧ γ < 1 ∧
      ClassOn 2 γ s ∧ Pointwise (S ∘ w) s ∧
      ∀ v g, Positive v → Pointwise (V ∘ w) v → Pointwise (G ∘ w) g → Auxiliary k q v g s := by
  obtain ⟨γ,C,hγ,hγ',hC,hh⟩ := holder_auxiliary hk0 hk q hm hM hA
  obtain ⟨s,w,hw,hreg,hjet⟩ := annulus_selection (S:=S) hC.le hγ
    (fun j => (field_auxiliary hA (he j) ((hS j).lower (by norm_num))).toBounds)
    (fun j => hh (hV j) (hG j) (hS j) (hs j) (he j))
  refine ⟨s,w,⟨γ,hγ.le⟩,hw,hγ,hγ',fun _ hx => hreg _ (mem_inside hx),?_,?_⟩
  · intro x hx
    exact (hjet x hx).1.congr' (Eventually.of_forall fun j => extend_eq _ hx)
  · intro v g hv hV' hG'
    have h₄ (j) : Smooth 4 (extend (S (w j))) :=
      fun x hx => extend_regular hx (hS (w j) x hx)
    exact auxiliary_limit hk hA (fun j => (he (w j)).extend)
      (fun j => (hs (w j)).replace_support (regular_of_contDiffAt ((h₄ j).lower (by norm_num)))
        (fun _ hx => (extend_eq _ hx).symm)) hv hV' hG'
      (fun j => (h₄ j).lower (by norm_num)) (fun _ hx => (hreg _ (mem_inside hx)).cont) hjet

end PrescribedLp
