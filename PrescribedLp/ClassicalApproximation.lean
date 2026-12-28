import PrescribedLp.JetConvergence
import PrescribedLp.AuxiliarySmoothing

/-! # Approximation of a classical solution of (3.2)

The solutions for the smoothed pair of data converge in C², after passing
to a subsequence. By uniqueness the limit is the original solution.
-/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

structure Regularization (k : ℕ) (q : ℝ) (v g s : Ambient n → ℝ)
    (V G S : ℕ → Ambient n → ℝ) : Prop where
  shift : ∀ i, Smooth 2 (V i)
  datum : ∀ i, Smooth 2 (G i)
  positive : ∀ i, Positive (V i)
  smooth : ∀ i, Smooth 4 (S i)
  homogeneous : ∀ i t, 0 < t → ∀ y, S i (t • y) = t * S i y
  solves : ∀ i, Auxiliary k q (V i) (G i) (S i)
  shift_limit : UniformJets V (annulus v)
  datum_limit : UniformJets G (annulus g)
  solution_limit : UniformJets S (extend s)

theorem UniformJets.pointwise (h : UniformJets F (annulus f)) : Pointwise F f := by
  intro x hx
  have ht := h.val.tendsto_at (mem_inside hx)
  rwa [annulus_eq _ hx] at ht

theorem UniformJets.identify (h : UniformJets (extend ∘ S) u)
    (he : ∀ x, ‖x‖ = 1 → u x = s x) : ∀ y ∈ inside n, u y = extend s y := by
  intro y hy
  have hn := band_ne (shell_sub n (inside_sub n hy))
  let z : Ambient n := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hn
  have hv := h.val.tendsto_at (mem_inside hz)
  rw [he z hz] at hv
  have hu : Tendsto (fun j => (extend ∘ S) j y) atTop (𝓝 (extend s y)) := by
    apply (tendsto_const_nhds (x:=‖y‖) |>.mul hv).congr'
    exact Eventually.of_forall fun j => by
      change ‖y‖ * extend (S j) z = extend (S j) y
      rw [extend_eq _ hz]
      rfl
  exact tendsto_nhds_unique (h.val.tendsto_at hy) hu

theorem AuxiliarySequence.converges (h : AuxiliarySequence k q V G S a M A)
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hv : Positive v) (hg : Positive g) (hs : Auxiliary k q v g s)
    (hV : UniformJets V (annulus v)) (hG : UniformJets G (annulus g)) :
    ∃ (V' G' S' : ℕ → Ambient n → ℝ) (γ : ℝ≥0),
      0 < γ ∧ γ < 1 ∧ ClassOn 2 γ (extend s) ∧ Regularization k q v g s V' G' S' := by
  obtain ⟨γ,C,hγ,hγ',hC,hh⟩ := holder_auxiliary hk0 hk q h.lower h.upper h.bound
  obtain ⟨u,w,hw,hreg,h₀,h₁,h₂⟩ := annulus_selection_uniform (S:=S) hC.le hγ
    (fun j => (field_auxiliary h.bound (h.estimates j) ((h.smooth j).lower (by norm_num))).toBounds)
    (fun j => hh (h.shift j) (h.datum j) (h.smooth j) (h.solves j) (h.estimates j))
  have hl : UniformJets (extend ∘ (S ∘ w)) u := ⟨h₀,h₁,h₂⟩
  have hd (j) : Smooth 4 (extend (S (w j))) :=
    fun x hx => extend_regular hx (h.smooth (w j) x hx)
  have he (j) : Auxiliary k q (V (w j)) (G (w j)) (extend (S (w j))) :=
    (h.solves (w j)).replace_support (regular_of_contDiffAt ((hd j).lower (by norm_num)))
      (fun _ hx => (extend_eq _ hx).symm)
  have hv' := hV.subseq hw
  have hg' := hG.subseq hw
  have hl' := auxiliary_limit hk h.bound (fun j => (h.estimates (w j)).extend) he hv
    hv'.pointwise hg'.pointwise (fun j => (hd j).lower (by norm_num))
    (fun _ hx => (hreg _ (mem_inside hx)).cont) hl.limit
  have heq := hl.identify (hl'.unique hs hk hq hv hg)
  refine ⟨V ∘ w,G ∘ w,extend ∘ (S ∘ w),⟨γ,hγ.le⟩,hγ,hγ',?_,fun j => (h.shift (w j)).smooth,
    fun j => (h.datum (w j)).smooth,fun j x hx => h.lower.trans_le ((h.shift (w j)).lower x hx),
    hd,fun j => extend_homogeneous (S (w j)),he,hv',hg',hl.congr heq⟩
  intro x hx
  apply (hreg x (mem_inside hx)).congr
  filter_upwards [(inside_open n).mem_nhds (mem_inside hx)] with y hy
  exact (heq y hy).symm

theorem Auxiliary.regularization (h : Auxiliary k q v g s) (hk0 : 0 < k) (hk : k ≤ n)
    (hq : 1 < q) (hv : Positive v) (hg : Positive g) (hv' : Smooth 2 v) (hg' : Smooth 2 g) :
    ∃ (V G S : ℕ → Ambient n → ℝ) (γ : ℝ≥0),
      0 < γ ∧ γ < 1 ∧ ClassOn 2 γ (extend s) ∧ Regularization k q v g s V G S := by
  obtain ⟨a,b,ha,hb,hvB⟩ := field_family (smooth_blend hv') hv
  obtain ⟨c,d,hc,_,hgB⟩ := field_family (smooth_blend hg') hg
  have H := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hv₀ := hvB 1 H
  have hg₀ := hgB 1 H
  rw [blend_one] at hv₀ hg₀
  obtain ⟨V,G,S,_,_,_,hh,hvlim,hglim⟩ :=
    smooth_auxiliary_family (V:=fun _ => v) (G:=fun _ => g) hk0 hk hq
      (lt_min ha hc) (hb.trans_le (le_max_left b d))
      (fun _ => hv₀.enlarge (min_le_left _ _) (le_max_left _ _))
      (fun _ => hg₀.enlarge (min_le_right _ _) (le_max_right _ _))
  exact hh.converges hk0 hk (zero_lt_one.trans hq) hv hg h
    (uniform_jets_of_close (lt_min ha hc) hvlim) (uniform_jets_of_close (lt_min ha hc) hglim)

end PrescribedLp
