import PrescribedLp.SmoothingData

/-! # Convergence of second derivatives along moving frames -/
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

theorem clm_limit {L : ℕ → Y →L[ℝ] Z} {l : Y →L[ℝ] Z} {u : ℕ → Y} {y : Y}
    (h : Tendsto L atTop (𝓝 l)) (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun j => L j (u j)) atTop (𝓝 (l y)) := by
  have hc : Continuous (fun p : (Y →L[ℝ] Z) × Y => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (l,y)).comp (h.prodMk_nhds hu)

structure MovingJet (B : ℕ → Ambient n → Y) (b : Ambient n → Y)
    (X : ℕ → Ambient n) (x : Ambient n) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 2 (B i) (X i)
  regular : ContDiffAt ℝ 2 b x
  val : Tendsto (fun i => B i (X i)) atTop (𝓝 (b x))
  first : ∀ {U y}, Tendsto U atTop (𝓝 y) →
    Tendsto (fun i => fderiv ℝ (B i) (X i) (U i)) atTop (𝓝 (fderiv ℝ b x y))
  second : ∀ {U y W z}, Tendsto U atTop (𝓝 y) → Tendsto W atTop (𝓝 z) →
    Tendsto (fun i => fderiv ℝ (fderiv ℝ (B i)) (X i) (U i) (W i)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ b) x y z))

theorem MovingJet.of_dist (hb : ∀ i, ContDiffAt ℝ 2 (B i) (X i))
    (hf : ContDiffAt ℝ 2 b₀ x) (hx : Tendsto X atTop (𝓝 x))
    (h₀ : Tendsto (fun i => dist (B i (X i)) (b₀ (X i))) atTop (𝓝 0))
    (h₁ : Tendsto (fun i => dist (fderiv ℝ (B i) (X i)) (fderiv ℝ b₀ (X i))) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => dist (fderiv ℝ (fderiv ℝ (B i)) (X i))
      (fderiv ℝ (fderiv ℝ b₀) (X i))) atTop (𝓝 0)) : MovingJet B b₀ X x := by
  have hd := hf.fderiv_right (m:=1) le_rfl
  have hdd := hd.fderiv_right (m:=0) le_rfl
  have ht := tendsto_close (hd.continuousAt.tendsto.comp hx) h₁
  have ht' := tendsto_close (hdd.continuousAt.tendsto.comp hx) h₂
  exact ⟨hb,hf,tendsto_close (hf.continuousAt.tendsto.comp hx) h₀,
    fun h => clm_limit ht h,fun h h' => clm_limit (clm_limit ht' h) h'⟩

theorem MovingJet.prod (h : MovingJet B b₀ X x) (h' : MovingJet D' d₀ X x) :
    MovingJet (fun i y => (B i y,D' i y)) (fun y => (b₀ y,d₀ y)) X x := by
  refine ⟨fun i => (h.smooth i).prodMk (h'.smooth i),h.regular.prodMk h'.regular,
    h.val.prodMk_nhds h'.val,?_,?_⟩
  · intro U u hu
    simp only [fun i => ((h.smooth i).differentiableAt two_ne_zero).fderiv_prodMk
      ((h'.smooth i).differentiableAt two_ne_zero),
      (h.regular.differentiableAt two_ne_zero).fderiv_prodMk
        (h'.regular.differentiableAt two_ne_zero)]
    exact (h.first hu).prodMk_nhds (h'.first hu)
  · intro U u W w hu hw
    simp only [fun i => deriv₂_prod (h.smooth i) (h'.smooth i),deriv₂_prod h.regular h'.regular]
    exact (h.second hu hw).prodMk_nhds (h'.second hu hw)

theorem MovingJet.comp {φ : Y → Z} (h : MovingJet B b₀ X x)
    (hφ : ContDiffAt ℝ 2 φ (b₀ x)) (hφ' : ∀ i, ContDiffAt ℝ 2 φ (B i (X i))) :
    MovingJet (fun i => φ ∘ B i) (φ ∘ b₀) X x := by
  have hd := hφ.fderiv_right (m:=1) le_rfl
  have ht := hd.continuousAt.tendsto.comp h.val
  have ht' := (hd.fderiv_right (m:=0) le_rfl).continuousAt.tendsto.comp h.val
  refine ⟨fun i => (hφ' i).comp _ (h.smooth i),hφ.comp _ h.regular,
    hφ.continuousAt.tendsto.comp h.val,?_,?_⟩
  · intro U u hu
    simp only [fun i => fderiv_comp _ ((hφ' i).differentiableAt two_ne_zero)
      ((h.smooth i).differentiableAt two_ne_zero),fderiv_comp _
        (hφ.differentiableAt two_ne_zero) (h.regular.differentiableAt two_ne_zero),
      ContinuousLinearMap.comp_apply]
    exact clm_limit ht (h.first hu)
  · intro U u W w hu hw
    simp only [fun i => deriv₂_comp (h.smooth i) (hφ' i),deriv₂_comp h.regular hφ]
    exact (clm_limit ht (h.second hu hw)).add
      (clm_limit (clm_limit ht' (h.first hu)) (h.first hw))

theorem MovingJet.arc (h : MovingJet S s X x) (hx : Tendsto X atTop (𝓝 x))
    (hu : Tendsto U atTop (𝓝 y)) :
    Tendsto (fun i => Trace.second (S i) (X i) (U i)) atTop (𝓝 (Trace.second s x y)) := by
  simp only [Trace.second,fun i => arc_second (h.smooth i),arc_second h.regular,
    fun i => dir_pair (h.smooth i),dir_pair h.regular]
  exact (h.second hu hu).sub (h.first hx)

theorem MovingJet.total (h : MovingJet S s X x)
    (hd : ∀ i, ContDiffAt ℝ 3 (S i) (X i)) (hs : ContDiffAt ℝ 3 s x) :
    Tendsto (fun i => Trace.total (S i) (X i)) atTop (𝓝 (Trace.total s x)) := by
  unfold Trace.total
  apply tendsto_finsetSum
  intro i _
  simp only [fun j => hessian_pair (hd j),hessian_pair hs]
  exact h.second tendsto_const_nhds tendsto_const_nhds

end PrescribedLp
