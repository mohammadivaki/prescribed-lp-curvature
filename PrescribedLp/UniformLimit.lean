import PrescribedLp.UniformInputs
import PrescribedLp.AuxiliaryLimit

/-! # The auxiliary equation at limit points of a bounded family -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}
open EK

structure Family (k : ℕ) (q : ℝ) (V G : Ambient n → Seq ℝ) (S : ℕ → Ambient n → ℝ) : Prop where
  k_pos : 0 < k
  k_le : k ≤ n
  q_lower : 1 < q
  shift : ClassOn 1 1 V
  datum : ClassOn 1 1 G
  smooth : ∀ j, Smooth 3 (S j)
  ray : ∀ j, Ray (S j)
  solves : ∀ j, Auxiliary k q (slice V (idx j)) (slice G (idx j)) (S j)
  estimates : ∃ a b A, 0 < a ∧ 0 < b ∧ 0 < A ∧ ∀ j,
    Field (slice V (idx j)) a b ∧ Field (slice G (idx j)) a b ∧
    AuxiliaryEstimates (slice V (idx j)) (S j) A
  /-- Admissibility is preserved when the parameters converge. For C⁴
  solutions we use the estimates of §3 directly. In the fixed point
  problem for C² data we first regularize the two input functions. -/
  cluster : ∀ (φ : ℕ → ℕ) (v g : Ambient n → ℝ), Positive v →
    Pointwise (fun i => slice V (idx (φ i))) v →
    Pointwise (fun i => slice G (idx (φ i))) g →
    ∃ (s : Ambient n → ℝ) (γ : ℝ≥0),
      0 < γ ∧ γ < 1 ∧ ClassOn 2 γ s ∧ Auxiliary k q v g s

theorem Family.q_pos (h : Family k q V G S) : 0 < q := zero_lt_one.trans h.q_lower

theorem positive_all {c b : ℝ} (hc : 0 < c) (h : ∀ j, Field (slice V (idx j)) c b) (t : K) :
    Positive (slice V t) := by
  intro x hx
  exact hc.trans_le (denseRange_stoneCechUnit.induction_on (p:=fun u => c ≤ V x u) t
    (isClosed_le continuous_const (V x).continuous) (fun j => (h j).lower x hx))

theorem Family.positive (h : Family k q V G S) (t : K) :
    Positive (slice V t) ∧ Positive (slice G t) := by
  obtain ⟨_,_,_,ha,_,_,he⟩ := h.estimates
  exact ⟨positive_all ha (fun i => (he i).1) t,positive_all ha (fun i => (he i).2.1) t⟩

theorem slice_tendsto {a : Seq (H n α ℝ)} (ha : ∀ t, ∀ p : RoundSphere n, a t p = V p t)
    {t : K} {φ : ℕ → ℕ} (ht : Tendsto (fun j => a (idx (φ j))) atTop (𝓝 (a t))) :
    Pointwise (fun i => slice V (idx (φ i))) (slice V t) := by
  intro x hx
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have he : Tendsto (fun j => a (idx (φ j)) p) atTop (𝓝 (a t p)) :=
    ((HolderSpace.evalCLM p).continuous.tendsto _).comp ht
  simp_rw [ha] at he
  exact he

theorem Family.limit (h : Family k q V G S) {a : Seq (Pair n α)}
    (ha : ∀ t, Matches (a t) (slice V t) (slice G t)) (t : K) :
    ∃ (s : Ambient n → ℝ), Smooth 3 s ∧ Auxiliary k q (slice V t) (slice G t) s := by
  obtain ⟨φ,hφ⟩ := approx a t
  obtain ⟨hv,hg⟩ := h.positive t
  have hv' : Pointwise (fun i => slice V (idx (φ i))) (slice V t) :=
    slice_tendsto (a:=⟨fun z => (a z).1,a.continuous.fst⟩) (fun z => (ha z).shift) hφ.fst_nhds
  have hg' : Pointwise (fun i => slice G (idx (φ i))) (slice G t) :=
    slice_tendsto (a:=⟨fun z => (a z).2,a.continuous.snd⟩) (fun z => (ha z).datum) hφ.snd_nhds
  obtain ⟨s,γ,hγ,hγ',hr,hs⟩ := h.cluster φ _ _ hv hv' hg'
  obtain ⟨u,hu⟩ := hr.realize hγ hγ'.le
  have hu' := hs.replace_support (lift_regular u)
    (fun x hx => (hu ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩).symm)
  obtain ⟨ε,hε,hεγ⟩ := exists_between hγ
  have hd := regularity_of_solution (m:=0) hu' h.k_pos h.k_le h.q_pos hv hg hε hεγ.le
    (hεγ.trans hγ') le_rfl (by simpa using slice_class h.shift zero_lt_one le_rfl t)
    (by simpa using slice_class h.datum zero_lt_one le_rfl t)
  exact ⟨_,fun x hx => (hd x hx).cont,hu'⟩

theorem Family.solvable (h : Family k q V G S) (hα : α ≤ 1) {a : Seq (Pair n α)}
    (ha : ∀ t, Matches (a t) (slice V t) (slice G t)) (t : K) :
    Solves k q (a t) (solve k q (a t)) := by
  obtain ⟨s,h₃,hs⟩ := h.limit ha t
  obtain ⟨u,hu⟩ := smooth_value hα h₃
  have he := (ha t).solves (u:=u) (h.k_pos.trans_le h.k_le) h.k_le hα (h.positive t).1
    (h.positive t).2 hs (fun p => by rw [lift_coe,hu])
  rwa [he.eq h.k_le h.q_pos]

end PrescribedLp.Uniform
