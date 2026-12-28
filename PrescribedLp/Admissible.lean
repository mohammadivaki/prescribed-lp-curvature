import PrescribedLp.SpeedDerivative
import PrescribedLp.Composition
import PrescribedLp.TraceRadii

/-! # The open set of admissible data and support functions -/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

abbrev Pair (n : ℕ) (α : ℝ≥0) := H n α ℝ × H n α ℝ
abbrev Input (n : ℕ) (α : ℝ≥0) := Pair n α × C2 n α

variable {a : Pair n α} {b : Input n α} {q : ℝ}
  {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}

def pairPos (a : Pair n α) := ∀ p, 0 < a.1 p ∧ 0 < a.2 p

def bundle (n : ℕ) : Set (RoundSphere n × RoundSphere n) :=
  {z | ⟪z.1.val,z.2.val⟫ = 0}

theorem bundle_compact (n : ℕ) : IsCompact (bundle n) :=
  (isClosed_eq (continuous_fst.subtypeVal.inner continuous_snd.subtypeVal)
    continuous_const).isCompact

def rad (b : Input n α) (z : RoundSphere n × RoundSphere n) :=
  hessian b.2 z.1 z.2 z.2 + b.1.1 z.1

structure Admissible (b : Input n α) : Prop where
  data : pairPos b.1
  support : ∀ p, 0 < value b.2 p
  radii : ∀ z ∈ bundle n, 0 < rad b z

theorem eval_continuous {Z Y : Type} [TopologicalSpace Z] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (hα : 0 < α) {v : Z → H n α Y} {x : Z → RoundSphere n}
    (hv : Continuous v) (hx : Continuous x) : Continuous (fun z => v z (x z)) := by
  simpa only [Function.comp_apply,HolderSpace.evalCLM_apply] using
    ((HolderSpace.continuous_evalCLM (X:=RoundSphere n) (Y:=Y) hα).comp hx).clm_apply hv

theorem rad_continuous (n : ℕ) (hα : 0 < α) :
    Continuous (fun z : Input n α × (RoundSphere n × RoundSphere n) => rad z.1 z.2) :=
  (((eval_continuous hα (hessian.continuous.comp continuous_fst.snd) continuous_snd.fst).clm_apply
    continuous_snd.snd.subtypeVal).clm_apply continuous_snd.snd.subtypeVal).add
      (eval_continuous hα continuous_fst.fst.fst continuous_snd.fst)

theorem Admissible.nearby (h : Admissible b) (hα : 0 < α) :
    ∀ᶠ c in 𝓝 b, Admissible c := by
  have hv : Continuous (fun z : Input n α × RoundSphere n => z.1.1.1 z.2) :=
    eval_continuous hα continuous_fst.fst.fst continuous_snd
  have hg : Continuous (fun z : Input n α × RoundSphere n => z.1.1.2 z.2) :=
    eval_continuous hα continuous_fst.fst.snd continuous_snd
  have hu : Continuous (fun z : Input n α × RoundSphere n => value z.1.2 z.2) :=
    eval_continuous hα (value.continuous.comp continuous_fst.snd) continuous_snd
  have hd : ∀ᶠ c in 𝓝 b, ∀ p ∈ (univ : Set (RoundSphere n)),
      (0 < c.1.1 p ∧ 0 < c.1.2 p) ∧ 0 < value c.2 p :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun p _ =>
      ((hv.continuousAt.eventually (lt_mem_nhds (h.data p).1)).and
        (hg.continuousAt.eventually (lt_mem_nhds (h.data p).2))).and
          (hu.continuousAt.eventually (lt_mem_nhds (h.support p))))
  have hr : ∀ᶠ c in 𝓝 b, ∀ z ∈ bundle n, 0 < rad c z :=
    (bundle_compact n).eventually_forall_of_forall_eventually fun z hz =>
      (rad_continuous n hα).continuousAt.eventually (lt_mem_nhds (h.radii z hz))
  filter_upwards [hd,hr] with c hc hc'
  exact ⟨fun p => (hc p trivial).1,fun p => (hc p trivial).2,hc'⟩

theorem Admissible.eigen_pos (h : Admissible b) (hp : Principal b.2 p (b.1.1 p) r e) :
    ∀ i, 0 < r i := by
  intro i
  rw [← hp.eigen]
  exact h.radii (p,⟨(e i).val,mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i)⟩)
    (mem_tang.mp (e i).prop)

theorem Admissible.bounds (h : Admissible b) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ bundle n, 1/M ≤ rad b z ∧ rad b z ≤ M := by
  have hc : Continuous (rad b) :=
    ((((hessian b.2).continuous.comp continuous_fst).clm_apply continuous_snd.subtypeVal).clm_apply
      continuous_snd.subtypeVal).add (b.1.1.continuous.comp continuous_fst)
  obtain ⟨C,hC⟩ := (bundle_compact n).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := (bundle_compact n).exists_bound_of_continuousOn
    (hc.continuousOn.inv₀ fun z hz => (h.radii z hz).ne')
  let M := max 1 (max C D)
  have hm : 1 ≤ M := le_max_left _ _
  refine ⟨M,hm,fun z hz => ?_⟩
  have hp := h.radii z hz
  have hi := hD z hz
  change ‖(rad b z)⁻¹‖ ≤ D at hi
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at hi
  refine ⟨?_,(le_abs_self _).trans ((hC z hz).trans (le_max_of_le_right (le_max_left _ _)))⟩
  rw [one_div,inv_le_comm₀ (zero_lt_one.trans_le hm) hp]
  exact hi.trans (le_max_of_le_right (le_max_right _ _))

theorem Admissible.of_auxiliary (hn : 0 < n) (ha : pairPos a)
    {v g : Ambient n → ℝ} (hv : ∀ p : RoundSphere n, a.1 p = v p)
    (hs : Auxiliary k q v g (lift u)) : Admissible (a,u) := by
  refine ⟨ha,fun p => by rw [← lift_coe]; exact hs.2.1 _ (norm_sphere_point p),?_⟩
  rintro ⟨p,y⟩ hpy
  obtain ⟨r,hr,hpos,_⟩ := hs.2.2 _ (norm_sphere_point p)
  have hh := (hpos _).trans_le (hr.first_le hn (norm_sphere_point p) (norm_sphere_point y) hpy)
  rw [radii_lift,← hv] at hh
  exact hh

end PrescribedLp.Spherical
