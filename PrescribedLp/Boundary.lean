import PrescribedLp.Existence

/-! # The prescribed curvature at every boundary point -/

open Metric Filter Topology Set TauCeti
open scoped RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient

variable {n k ℓ : ℕ} {p : ℝ}

set_option maxHeartbeats 850000

/-- Theorem 1.1 at an arbitrary point z of the boundary. The support function
at the unit outward normal x equals ⟪z,x⟫. The same principal curvatures work
for every differentiable local extension of the Gauss map. -/
theorem theorem_1_1_boundary (hk0 : 1 ≤ k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hℓ : 2 ≤ ℓ) (f : RoundSphere n → ℝ)
    (hf : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) (hd : ContMDiff (𝓡 n) 𝓘(ℝ) ℓ f) :
    ∃ K : Set (Ambient n), IsCompact K ∧ (0 : Ambient n) ∈ interior K ∧
      (∀ z ∈ K, -z ∈ K) ∧ StrictConvex ℝ K ∧
      (∀ α : ℝ, 0 < α → α < 1 → BoundaryHolder K (ℓ+1) α) ∧
      ∀ z ∈ frontier K, ∃ (x : RoundSphere n)
        (e : OrthonormalBasis (Fin n) ℝ (tang (x : Ambient n))) (κ : Fin n → ℝ),
        (∀ y, OuterNormal K z y ↔ y = (x : Ambient n)) ∧
        (∃ N, LocalGauss K z x N ℓ) ∧
        (∀ i, 0 < κ i) ∧
        (∀ N : Ambient n → Ambient n, DifferentiableAt ℝ N z →
          (∀ᶠ w in 𝓝[frontier K] z, OuterNormal K w (N w)) →
            ∀ i, fderiv ℝ N z (e i) = κ i • (e i : Ambient n)) ∧
        f x * ⟪z,(x : Ambient n)⟫ ^ (p-1) *
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, κ i) = 1 := by
  obtain ⟨s,hs,⟨hg,hb⟩,_,hr⟩ := theorem_1_1 hk0 hk hp hpk hℓ f hf he hd
  refine ⟨body s,hg.compact,hg.interior,hg.symmetric,hg.strictlyConvex,hb,?_⟩
  have hc (z) (hz : ‖z‖ = 1) : ContDiffAt ℝ 3 s z :=
    (hr (1/2) (by norm_num) (by norm_num) z hz).cont.of_le
      (by exact_mod_cast (show 3 ≤ ℓ+1 by omega))
  rw [← hg.boundary]
  rintro _ ⟨x,rfl⟩
  have hx := unit_norm x
  obtain ⟨N,_,_,hN,_⟩ := hg.curvature x hx
  obtain ⟨e,κ,hκ,_,heig,heq⟩ := principal_curvatures (by omega) hs hc hx
  refine ⟨x,e,κ,hg.normal x hx,⟨N,hN⟩,hκ,?_,?_⟩
  · rw [hg.boundary]
    exact heig
  · rw [sphereExtend_coe] at heq
    exact heq

end PrescribedLp
