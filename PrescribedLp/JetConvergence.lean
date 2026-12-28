import PrescribedLp.MovingJet

/-! # Uniform convergence through order two on a neighborhood of the sphere -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {X U W : ℕ → Ambient n} {z : Ambient n} {r : ℕ → ℕ}
    {B : ℕ → Ambient n → Y} {b₀ : Ambient n → Y}
    {D' : ℕ → Ambient n → Z} {d₀ : Ambient n → Z}

structure UniformJets (F : ℕ → Ambient n → ℝ) (f : Ambient n → ℝ) : Prop where
  val : TendstoUniformlyOn F f atTop (inside n)
  first : TendstoUniformlyOn (D F) (fderiv ℝ f) atTop (inside n)
  second : TendstoUniformlyOn (D (D F)) (fderiv ℝ (fderiv ℝ f)) atTop (inside n)

theorem UniformJets.limit (h : UniformJets F f) : JetLimit F f := by
  intro x hx
  have hi := mem_inside hx
  exact ⟨h.val.tendsto_at hi,h.first.tendsto_at hi,by
    simpa only [dist_eq_norm,D] using tendsto_iff_dist_tendsto_zero.mp (h.second.tendsto_at hi)⟩

theorem UniformJets.subseq (h : UniformJets F f) (hr : StrictMono r) :
    UniformJets (F ∘ r) f :=
  ⟨subseq_uniform h.val hr,subseq_uniform h.first hr,subseq_uniform h.second hr⟩

omit [NormedSpace ℝ Y] in
theorem uniform_at_moving (h : TendstoUniformlyOn B b₀ atTop (inside n))
    (hX : ∀ i, ‖X i‖ = 1) :
    Tendsto (fun j => dist (B j (X j)) (b₀ (X j))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm]
  exact hj _ (mem_inside (hX j))

theorem UniformJets.moving (h : UniformJets F f) (hd : ∀ i, Smooth 2 (F i))
    (hf : Smooth 2 f) (hX : ∀ i, ‖X i‖ = 1) (hx : ‖x‖ = 1) (ht : Tendsto X atTop (𝓝 x)) :
    MovingJet F f X x :=
  MovingJet.of_dist (fun i => hd i _ (hX i)) (hf _ hx) ht
    (uniform_at_moving h.val hX) (uniform_at_moving h.first hX)
    (uniform_at_moving h.second hX)

omit [NormedSpace ℝ Y] in
theorem uniform_of_tolerance (ha : 0 < a)
    (h : ∀ i x, dist (B i x) (b₀ x) ≤ tolerance a i) :
    TendstoUniformlyOn B b₀ atTop (inside n) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tolerance_tendsto ha).eventually (gt_mem_nhds hε)] with j hj
  intro y _
  rw [dist_comm]
  exact (h j y).trans_lt hj

theorem uniform_jets_of_close (ha : 0 < a)
    (h : ∀ i, CloseJets (F i) f (tolerance a i)) : UniformJets F f :=
  ⟨uniform_of_tolerance ha fun j => (h j).val,
    uniform_of_tolerance ha fun j => (h j).first,
    uniform_of_tolerance ha fun j => (h j).second⟩

theorem UniformJets.congr (h : UniformJets S s) (he : ∀ y ∈ inside n, s y = u y) :
    UniformJets S u := by
  have hh (y) (hy : y ∈ inside n) : s =ᶠ[𝓝 y] u := by
    filter_upwards [(inside_open n).mem_nhds hy] with z hz
    exact he z hz
  refine ⟨?_,?_,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => (Metric.tendstoUniformlyOn_iff.mp h.val ε hε).mono
      fun _ hi y hy => by rw [← he y hy]; exact hi y hy
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => (Metric.tendstoUniformlyOn_iff.mp h.first ε hε).mono
      fun _ hi y hy => by rw [← (hh y hy).fderiv_eq]; exact hi y hy
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => (Metric.tendstoUniformlyOn_iff.mp h.second ε hε).mono
      fun _ hi y hy => by rw [← (hh y hy).fderiv.fderiv_eq]; exact hi y hy

end PrescribedLp
