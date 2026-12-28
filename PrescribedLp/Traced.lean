import PrescribedLp.UniformSection

/-! # Differentiable families in the uniform norm

We test the derivatives of a family along an arbitrary map from a compact set.
In the application this map is the inclusion of the sphere in Euclidean space.
-/
open Filter Metric Set Topology
open scoped ContDiff
noncomputable section
namespace PrescribedLp.Spherical

variable {E Y Z K V W : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace K] [CompactSpace K] {z : Z} {j : K → E} {r : ℕ}
    {f : Z → E → Y} {g : Z → E → V}

set_option maxHeartbeats 650000

def Traced (j : K → E) (f : Z → E → Y) (z : Z) : Prop :=
  ∃ A : Z → C(K,Y), DifferentiableAt ℝ A z ∧ ∀ᶠ u in 𝓝 z, ∀ p, A u p = f u (j p)

namespace Traced

omit [CompactSpace K] in
theorem congr (h : Traced j f z) {f' : Z → E → Y}
    (he : ∀ᶠ u in 𝓝 z, ∀ p, f u (j p) = f' u (j p)) : Traced j f' z := by
  obtain ⟨A,hA,hf⟩ := h
  exact ⟨A,hA,(hf.and he).mono fun u hu p => (hu.1 p).trans (hu.2 p)⟩

omit [CompactSpace K] in
theorem realize (h : Traced j f z) {A : Z → C(K,Y)}
    (he : ∀ᶠ u in 𝓝 z, ∀ p, A u p = f u (j p)) : DifferentiableAt ℝ A z := by
  obtain ⟨B,hB,hf⟩ := h
  exact hB.congr_of_eventuallyEq ((he.and hf).mono fun _ hu =>
    ContinuousMap.ext fun p => (hu.1 p).trans (hu.2 p).symm)

theorem prod (hf : Traced j f z) (hg : Traced j g z) :
    Traced j (fun u x => (f u x,g u x)) z := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  let L : C(K,Y) × C(K,V) →L[ℝ] C(K,Y × V) :=
    { toFun := fun a => a.1.prodMk a.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := ContinuousMap.continuous_prodMk }
  exact ⟨_,L.differentiableAt.comp z (hA.prodMk hB),(ha.and hb).mono fun _ hu p =>
    Prod.ext (hu.1 p) (hu.2 p)⟩

theorem near (hf : Traced j f z) {U : Set Y}
    (ho : IsOpen U) (hu : ∀ p, f z (j p) ∈ U) :
    ∀ᶠ u in 𝓝 z, ∀ p, f u (j p) ∈ U := by
  obtain ⟨A,hA,ha⟩ := hf
  have he (p : K) : A z p ∈ U := by rw [ha.self_of_nhds]; exact hu p
  have hh := ContinuousMap.eventually_mapsTo isCompact_univ ho
    (show MapsTo (A z) univ U from fun t _ => he t)
  filter_upwards [ha,hA.continuousAt.eventually hh] with u hu' hU p
  rw [← hu']
  exact hU (mem_univ p)

theorem post (hf : Traced j f z) {φ : Y → V}
    (hφ : ∀ p, ContDiffAt ℝ 1 φ (f z (j p))) :
    Traced j (fun u => φ ∘ f u) z := by
  let U := interior {y | ContDiffAt ℝ 1 φ y}
  have hm (p : K) : f z (j p) ∈ U :=
    mem_interior_iff_mem_nhds.mpr ((hφ p).eventually (by simp))
  have hd : ContDiffOn ℝ 1 φ U := fun _ hy =>
    (show ContDiffAt ℝ 1 φ _ from interior_subset hy).contDiffWithinAt
  have hg := hf.near isOpen_interior hm
  obtain ⟨A,hA,ha⟩ := hf
  have he (p : K) : A z p ∈ U := by rw [ha.self_of_nhds]; exact hm p
  have hc := (ContinuousMap.contDiffAt_mkD_comp (𝕜:=ℝ) (g:=A z) 1
    isOpen_interior hd he 0).differentiableAt (by simp)
  refine ⟨_,hc.comp z hA,?_⟩
  filter_upwards [ha,hg] with u hu hg' p
  have ht (p : K) : A u p ∈ U := (hu p).symm ▸ hg' p
  have hd' := hd.continuousOn.comp_continuous (A u).continuous ht
  change ContinuousMap.mkD (φ ∘ A u) 0 p = φ (f u (j p))
  rw [ContinuousMap.mkD_apply_of_continuous hd',Function.comp_apply,hu]

end Traced

end PrescribedLp.Spherical
