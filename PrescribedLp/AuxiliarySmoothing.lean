import PrescribedLp.SmoothingData
import PrescribedLp.AuxiliaryTheorem

/-! # Closure of the auxiliary problem for C² input data -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

structure AuxiliarySequence (k : ℕ) (q : ℝ) (V G S : ℕ → Ambient n → ℝ)
    (a M A : ℝ) : Prop where
  lower : 0 < a
  upper : 0 < M
  bound : 0 < A
  shift : ∀ i, Field (V i) a M
  datum : ∀ i, Field (G i) a M
  smooth : ∀ i, Smooth 4 (S i)
  solves : ∀ i, Auxiliary k q (V i) (G i) (S i)
  estimates : ∀ i, AuxiliaryEstimates (V i) (S i) A

theorem smooth_auxiliary_family (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (ha : 0 < a) (hM : 0 < M) (hv : ∀ i, Field (V i) a M) (hg : ∀ i, Field (G i) a M) :
    ∃ (V' G' S : ℕ → Ambient n → ℝ) (b B A : ℝ), AuxiliarySequence k q V' G' S b B A ∧
      (∀ j, CloseJets (V' j) (annulus (V j)) (tolerance a j)) ∧
      (∀ j, CloseJets (G' j) (annulus (G j)) (tolerance a j)) := by
  obtain ⟨B,hB,hb⟩ := smoothing_bound n ha hM
  choose V' hdv hv' hvlim using fun j => hb (V j) (hv j) j
  choose G' hdg hg' hglim using fun j => hb (G j) (hg j) j
  have ha' := half_pos ha
  have hs (j) : ∃ s, Smooth 4 s ∧ Auxiliary k q (V' j) (G' j) s := by
    obtain ⟨s,he,_,_,hr⟩ := theorem_3_3 hk0 hk hq ((hv' j).positive ha') ((hg' j).positive ha')
      (fun _ _ => (hdv j).contDiffAt.of_le (by simp))
      (fun _ _ => (hdg j).contDiffAt.of_le (by simp))
    exact ⟨s,fun _ hx => ((hr (1/2) (by norm_num) (by norm_num)).1 _ hx).cont.of_le
      (by norm_num),he⟩
  choose S hd he using hs
  obtain ⟨A,hA,hest⟩ := raw_uniform_auxiliary n ha' hB
  exact ⟨V',G',S,a/2,2*B,A,⟨ha',by positivity,hA,fun j => (hv' j).field,fun j => (hg' j).field,
    hd,he,fun j => hest k hk0 hk q hq _ _ _ (hv' j) (hg' j) (hd j) (he j)⟩,hvlim,hglim⟩

/-- Solvability at a limit of data with uniformly bounded second derivatives.
The limit data need only converge pointwise on the sphere. -/
theorem auxiliary_limit_C2 (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (ha : 0 < a) (hM : 0 < M) (hv : ∀ i, Field (V i) a M) (hg : ∀ i, Field (G i) a M)
    (hv' : Pointwise V v) (hg' : Pointwise G g) :
    ∃ (s : Ambient n → ℝ) (γ : ℝ≥0), 0 < γ ∧ γ < 1 ∧ ClassOn 2 γ s ∧ Auxiliary k q v g s := by
  obtain ⟨V',G',S,b,B,A,h,hvlim,hglim⟩ := smooth_auxiliary_family hk0 hk hq ha hM hv hg
  have hp : Positive v := fun x hx => ha.trans_le (ge_of_tendsto (hv' _ hx)
    (Eventually.of_forall fun j => (hv j).lower _ hx))
  obtain ⟨s,w,γ,hw,hγ,hγ',hc,_,he⟩ := auxiliary_selection hk0 hk h.lower h.upper h.bound
    h.shift h.datum h.smooth h.solves h.estimates
  exact ⟨s,γ,hγ,hγ',hc,he v g hp
    (fun x hx => (pointwise_of_close ha hvlim hv' x hx).comp hw.tendsto_atTop)
    (fun x hx => (pointwise_of_close ha hglim hg' x hx).comp hw.tendsto_atTop)⟩

end PrescribedLp
