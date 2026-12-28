import PrescribedLp.GradientBody
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Principal curvatures of the reconstructed hypersurface

The inverse Gauss map has a radial kernel in ambient space. We extend it off
the unit sphere by a normal term that vanishes on the sphere and has radial
derivative 2x at x. The local inverse extends the Gauss map off the boundary.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient
open ChouWang

variable {n k : ℕ} {x y z v : Ambient n} {s f : Ambient n → ℝ} {p : ℝ} {m : WithTop ℕ∞}

def chart (s : Ambient n → ℝ) (y : Ambient n) := X s y + (‖y‖ ^ 2 - 1) • y

theorem chart_unit (s : Ambient n → ℝ) (hy : ‖y‖ = 1) :
    chart s y = X s y := by simp [chart,hy]

theorem chart_regular (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ (m+1) s x) :
    ContDiffAt ℝ m (chart s) x := by
  have hn : ContDiffAt ℝ m (fun u : Ambient n => ‖u‖) x :=
    contDiffAt_id.norm ℝ (show x ≠ 0 by intro h; simp [h] at hx)
  exact (X_regular hx hs).add (((hn.pow 2).sub contDiffAt_const).fun_smul contDiffAt_id)

theorem chart_deriv (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x) (v : Ambient n) :
    fderiv ℝ (chart s) x v = fderiv ℝ (X s) x v + (2 * ⟪x,v⟫) • x := by
  have h := (X_regular_two hx hs).differentiableAt (by simp)
  have he := h.hasFDerivAt.fun_add (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sub_const 1).fun_smul (hasFDerivAt_id (𝕜 := ℝ) x))
  simp only [id_eq] at he
  unfold chart
  rw [he.fderiv]
  simp [two_smul,two_mul,hx]

theorem chart_injective (hn : 0 < n) (hp : Prescribed k p f s) (hx : ‖x‖ = 1)
    (hs : ContDiffAt ℝ 3 s x) : Function.Injective (fderiv ℝ (chart s) x) := by
  have hh (v : Ambient n) (hv : fderiv ℝ (chart s) x v = 0) : v = 0 := by
    rw [chart_deriv hx hs] at hv
    have hh := congrArg (fun w : Ambient n => ⟪w,x⟫) hv
    have hr : ⟪fderiv ℝ (X s) x v,x⟫ = 0 :=
      radial_pair (extend_homogeneous _) (extend_regular hx hs) _
    rw [inner_add_left,hr,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,inner_zero_left] at hh
    have ht : ⟪x,v⟫ = 0 := by linarith
    rw [ht, mul_zero,zero_smul,add_zero] at hv
    by_contra hne
    have hpos := X_positive hn hp hx hs (norm_smul_inv_norm (𝕜 := ℝ) hne)
      (by rw [real_inner_smul_right,ht,mul_zero])
    rw [map_smul,hv,smul_zero,inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  intro u v huv
  exact sub_eq_zero.mp (hh _ (by rw [map_sub,huv,sub_self]))

theorem chart_equiv (hn : 0 < n) (hp : Prescribed k p f s) (hx : ‖x‖ = 1)
    (hs : ContDiffAt ℝ 3 s x) : ∃ A : Ambient n ≃L[ℝ] Ambient n,
      HasFDerivAt (chart s) (A : Ambient n →L[ℝ] Ambient n) x := by
  let T := (fderiv ℝ (chart s) x).toLinearMap
  have hT : Function.Injective T := chart_injective hn hp hx hs
  let e := LinearEquiv.ofBijective T ⟨hT,LinearMap.injective_iff_surjective.mp hT⟩
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  have hc : ContDiffAt ℝ 2 (chart s) x := chart_regular hx hs
  exact (hc.differentiableAt (by norm_num)).hasFDerivAt

/-- A local representation of the Gauss map by an ambient function.
The level set condition exhibits the boundary near z as a hypersurface. -/
def LocalGauss (K : Set (Ambient n)) (z x : Ambient n)
    (N : Ambient n → Ambient n) (m : WithTop ℕ∞) : Prop :=
  N z = x ∧ ContDiffAt ℝ m N z ∧
  (∀ᶠ w in 𝓝[frontier K] z, OuterNormal K w (N w)) ∧
  (∀ᶠ w in 𝓝 z, w ∈ frontier K ↔ ‖N w‖ = 1) ∧
  Function.Bijective (fderiv ℝ N z)

theorem local_normal (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1)
    {N : Ambient n → Ambient n} (he : ∀ᶠ y in 𝓝 x, N (chart s y) = y) :
    ∀ᶠ w in 𝓝[frontier (body s)] (X s x), OuterNormal (body s) w (N w) := by
  let a : unitSphere n := ⟨x,by simpa [unitSphere]⟩
  have hm := (param_closedEmbedding hn hp hs).isEmbedding.map_nhds_eq a
  rw [param_range hn hp hs] at hm
  change map (param s) (𝓝 a) = 𝓝[frontier (body s)] (X s x) at hm
  rw [← hm,eventually_map]
  have hc : Tendsto (fun u : unitSphere n => (u : Ambient n)) (𝓝 a) (𝓝 x) :=
    continuous_subtypeVal.continuousAt
  filter_upwards [hc.eventually he] with u hu
  rw [chart_unit s (unit_norm u)] at hu
  exact (normal_X hn hp hs (unit_norm u)).mpr hu

theorem local_level_set (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1)
    {N : Ambient n → Ambient n} (he : ∀ᶠ y in 𝓝 x, N (chart s y) = y)
    (he' : ∀ᶠ w in 𝓝 (X s x), chart s (N w) = w) :
    ∀ᶠ w in 𝓝 (X s x), w ∈ frontier (body s) ↔ ‖N w‖ = 1 := by
  have hh := local_normal hn hp hs hx he
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh,he'] with w hw hw'
  constructor
  · intro hm
    exact (hw hm).1
  intro ht
  exact (frontier_iff hn hp hs).mpr ⟨N w,ht,hw'.symm.trans (chart_unit _ ht)⟩

theorem local_inverse_exists (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1)
    (hm : m ≠ 0) (hreg : ContDiffAt ℝ (m+1) s x) :
    ∃ N, LocalGauss (body s) (X s x) x N m ∧ ∀ᶠ y in 𝓝 (X s x), chart s (N y) = y := by
  obtain ⟨A,hA⟩ := chart_equiv hn hp hx (hs _ hx)
  have hc := chart_regular hx hreg
  have hh := hc.hasStrictFDerivAt hA hm
  let N := hc.localInverse hA hm
  have hleft : ∀ᶠ y in 𝓝 x, N (chart s y) = y := hh.eventually_left_inverse
  have hright : ∀ᶠ w in 𝓝 (chart s x), chart s (N w) = w := hh.eventually_right_inverse
  have hd : HasFDerivAt N (A.symm : Ambient n →L[ℝ] Ambient n) (chart s x) :=
    hh.to_localInverse.hasFDerivAt
  have hreg' : ContDiffAt ℝ m N (chart s x) := hc.to_localInverse hA hm
  have h0 := hleft.self_of_nhds
  rw [chart_unit s hx] at h0 hreg' hright hd
  refine ⟨N,⟨h0,hreg',local_normal hn hp hs hx hleft,local_level_set hn hp hs hx hleft hright,?_⟩,hright⟩
  rw [hd.fderiv]
  exact A.symm.bijective

theorem local_gauss_exists (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1)
    (hm : m ≠ 0) (hreg : ContDiffAt ℝ (m+1) s x) :
    ∃ N, LocalGauss (body s) (X s x) x N m := by
  obtain ⟨N,h,_⟩ := local_inverse_exists hn hp hs hx hm hreg
  exact ⟨N,h⟩

/-- The derivative of any differentiable extension of the Gauss map inverts
the differential of X in tangent directions. -/
theorem gauss_deriv (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1)
    {N : Ambient n → Ambient n} (hd : DifferentiableAt ℝ N (X s x))
    (hN : ∀ᶠ w in 𝓝[frontier (body s)] (X s x), OuterNormal (body s) w (N w))
    (hv : ‖v‖ = 1) (ho : ⟪x,v⟫ = 0) :
    fderiv ℝ N (X s x) (fderiv ℝ (X s) x v) = v := by
  have h1 := along_arc ((X_regular_two hx (hs _ hx)).differentiableAt (by simp)) v
  have h2 : Tendsto (X s ∘ arc x v) (𝓝 0) (𝓝[frontier (body s)] (X s x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun t => ?_⟩
    · simpa only [Function.comp_apply,arc_zero] using h1.continuousAt.tendsto
    · exact (frontier_iff hn hp hs).mpr ⟨_,norm_arc hx hv ho t,rfl⟩
  have he : N ∘ X s ∘ arc x v =ᶠ[𝓝 0] arc x v := by
    filter_upwards [h2.eventually hN] with t ht
    exact (normal_X hn hp hs (norm_arc hx hv ho t)).mp ht
  have h3 : DifferentiableAt ℝ N ((X s ∘ arc x v) 0) := by simpa
  have hh := ((h3.hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq he.symm).unique
    (arc_deriv x v 0)
  simpa only [Function.comp_apply,arc_zero,velocity_zero] using hh

/-- Equation (1.1) expressed in terms of the eigenvalues of the derivative
of the outward Gauss map on the tangent space. -/
theorem principal_curvatures (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ (tang x)) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧
      (∀ i, fderiv ℝ (X s) x (e i) = (κ i)⁻¹ • (e i : Ambient n)) ∧
      (∀ N : Ambient n → Ambient n, DifferentiableAt ℝ N (X s x) →
        (∀ᶠ w in 𝓝[frontier (body s)] (X s x), OuterNormal (body s) w (N w)) →
        ∀ i, fderiv ℝ N (X s x) (e i) = κ i • (e i : Ambient n)) ∧
      f x * ⟪X s x,x⟫ ^ (p-1) * elem k κ = 1 := by
  obtain ⟨r,hR,hr,he⟩ := (extend_prescribed hp).2.2.2 _ hx
  obtain ⟨e,heig⟩ := principal_frame hx (extend_homogeneous _) (extend_regular hx (hs _ hx)) hR
  refine ⟨e,fun i => (r i)⁻¹,fun i => inv_pos.mpr (hr i),?_,?_,?_⟩
  · intro i
    rw [inv_inv]
    exact heig i
  · intro N hd hN i
    have hh := gauss_deriv hn hp hs hx hd hN
      (show ‖(e i : Ambient n)‖ = 1 from e.norm_eq_one i) (mem_tang.mp (e i).property)
    have h' : fderiv ℝ (X s) x (e i) = r i • (e i : Ambient n) := heig i
    rw [h',map_smul] at hh
    exact (inv_smul_eq_iff₀ (hr i).ne').mpr hh.symm |>.symm
  · rw [X_support hx (hs _ hx),← extend_eq s hx]
    exact he

/-- The properties of the hypersurface constructed from a support function.
The ambient extensions of the local Gauss maps need only agree on the
boundary. The equation uses the eigenvalues of their tangential derivatives. -/
structure GeometricSolution (k : ℕ) (p : ℝ) (f s : Ambient n → ℝ)
    (m : WithTop ℕ∞) : Prop where
  compact : IsCompact (body s)
  interior : (0 : Ambient n) ∈ interior (body s)
  symmetric : ∀ z ∈ body s, -z ∈ body s
  strictlyConvex : StrictConvex ℝ (body s)
  embedding : IsClosedEmbedding (param s)
  boundary : range (param s) = frontier (body s)
  inverse : ∀ x, ‖x‖ = 1 → X s x = s x • x + sphericalGradient s x
  regular : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ m (X s) x
  support : ∀ x, ‖x‖ = 1 → IsGreatest ((fun z => ⟪z,x⟫) '' body s) (s x)
  normal : ∀ x, ‖x‖ = 1 → ∀ y, OuterNormal (body s) (X s x) y ↔ y = x
  curvature : ∀ x, ‖x‖ = 1 → ∃ (N : Ambient n → Ambient n)
      (e : OrthonormalBasis (Fin n) ℝ (tang x)) (κ : Fin n → ℝ),
    LocalGauss (body s) (X s x) x N m ∧
    (∀ i, 0 < κ i) ∧
    (∀ i, fderiv ℝ (X s) x (e i) = (κ i)⁻¹ • (e i : Ambient n)) ∧
    (∀ i, fderiv ℝ N (X s x) (e i) = κ i • (e i : Ambient n)) ∧
    f x * ⟪X s x,x⟫ ^ (p-1) * elem k κ = 1

/-- Reconstruction of the closed, origin-symmetric, strictly convex
hypersurface of §2. Here m denotes the regularity of the inverse Gauss map. -/
theorem reconstruct (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hm : m ≠ 0)
    (hreg : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ (m+1) s z) :
    GeometricSolution k p f s m := by
  refine ⟨body_compact hp, zero_mem_interior hp, fun _ => body_symmetric hp.2.2.1,
    body_strictConvex hp hs, param_closedEmbedding hn hp hs, param_range hn hp hs,
    fun _ hx => X_eq hx (hs _ hx), fun _ hx => X_regular hx (hreg _ hx),
    fun _ hx => support_value hn hp hs hx, fun _ hx _ => normal_X hn hp hs hx, ?_⟩
  intro x hx
  obtain ⟨N,hN⟩ := local_gauss_exists hn hp hs hx hm (hreg _ hx)
  obtain ⟨e,κ,hκ,hX,hν,he⟩ := principal_curvatures hn hp hs hx
  exact ⟨N,e,κ,hN,hκ,hX,hν N (hN.2.1.differentiableAt hm) hN.2.2.1,he⟩

theorem reconstruct_two (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) :
    GeometricSolution k p f s 2 := reconstruct hn hp hs (by norm_num) hs

end PrescribedLp.Gradient

