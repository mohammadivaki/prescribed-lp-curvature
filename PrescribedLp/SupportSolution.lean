import PrescribedLp.Bootstrap

/-! # Regularity of a single solution for all admissible orders and exponents -/
open Metric Filter Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Spherical

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {n k ℓ : ℕ} {a M p q δ : ℝ} {f s : Ambient n → ℝ}
set_option maxHeartbeats 850000



/-- For C² data we approximate by smooth positive even data, extract a
subsequence, and apply the regularity argument to the limiting equation.
The same support function works for all higher orders allowed by f. -/
theorem regular_from_smooth (hk0 : 0 < k) (hk : k < n)
    (hp : 1 < p) (hpk : p < k + 1) (hf : Positive f) (he : SymmetricData f)
    (hd : EK.Smooth 2 f) (hsolve : SmoothSolvability n k p) :
    ∃ s, Prescribed k p f s ∧ Ray s ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → EK.Smooth ℓ f →
      ∀ α : ℝ, 0 < α → α < 1 → ClassOn (ℓ+1) α s := by
  obtain ⟨s,γ,hs,hγ,hγ',hr⟩ := existence_by_approximation hk0 hk.le hp hpk hf he hd hsolve
  let β : ℝ≥0 := ⟨γ,hγ.le⟩
  have hb : 0 < β := NNReal.coe_pos.mp hγ
  have hb' : β ≤ 1 := NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact hγ'.le)
  obtain ⟨u,hu⟩ := ClassOn.realize (α:=β) (s:=s) hr hb hb'
  have hu' (x : Ambient n) (hx : ‖x‖ = 1) : lift u x = s x :=
    hu ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hev : SymmetricData (lift u) := fun x hx => by
    rw [hu' _ (by rwa [norm_neg]),hu' _ hx,hs.2.2.1 x hx]
  have haux := (prescribed_iff_auxiliary hk0.ne' hk.le hf hs.2.2.1).mp hs
  have hfix := (haux.change_data (v':=lift u) (fun x hx => (hu' x hx).symm)
    (g':=rootDatum k f) (fun _ _ => rfl)).replace_support (lift_regular u)
      (fun x hx => (hu' x hx).symm)
  have hu₀ := (prescribed_iff_auxiliary hk0.ne' hk.le hf hev).mpr hfix
  refine ⟨lift u,hu₀,lift_ray u,fun ℓ hℓ hd' => ?_⟩
  exact fixed_regularity hfix hk0 hk.le (zero_lt_one.trans (exponent_bounds hk0 hp hpk).1)
    hb (rootDatum_positive hk.le hf) hℓ (rootDatum_smooth hk.le hf hd')

/-- Passage to finite differentiability in Theorem 1.1. -/
theorem finite_data (hk0 : 0 < k) (hk : k < n)
    (hp : 1 < p) (hpk : p < k + 1) (hℓ : 2 ≤ ℓ) (hf : Positive f) (he : SymmetricData f)
    (hd : EK.Smooth ℓ f) (hsolve : SmoothSolvability n k p) :
    ∃ s, Prescribed k p f s ∧ HypersurfaceSolution k p f s ℓ ∧
      Ray s ∧ ∀ α : ℝ, 0 < α → α < 1 → ClassOn (ℓ+1) α s := by
  obtain ⟨s,hs,hr,hc⟩ := regular_from_smooth hk0 hk hp hpk hf he
    (hd.lower (by exact_mod_cast hℓ)) hsolve
  have hh := hc ℓ hℓ hd
  exact ⟨s,hs,hs.to_hypersurface (hk0.trans hk) hℓ hh,hr,hh⟩

/-- Smoothness of the boundary for smooth data. The local defining function
does not depend on the order of differentiability. -/
theorem smooth_boundary (hn : 0 < n) (h : Prescribed k p f s)
    (hs : EK.Smooth ∞ s) : BoundaryRegular (body s) ∞ := by
  have hr : EK.Smooth 3 s := hs.lower (by simp)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (frontier_iff hn h hr).mp hy
  obtain ⟨N,hN,he⟩ := local_inverse_exists hn h hr hx (m:=∞) (by simp)
    (by simpa using hs _ hx)
  have hc (i : ℕ) : LocalGauss (body s) (X s x) x N i :=
    ⟨hN.1,hN.2.1.of_le (by simp),hN.2.2⟩
  refine ⟨defining s N,contDiffAt_infty.mpr ?_,
    (defining_regular hx (hr _ hx) one_ne_zero (hc 1) he).2⟩
  intro i
  exact (defining_regular hx (hr _ hx) (Nat.succ_ne_zero i) (hc (i+1)) he).1.of_le
    (by exact_mod_cast (show i ≤ i+1+1 by omega))

theorem smooth_data (hk0 : 0 < k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hf : Positive f) (he : SymmetricData f) (hd : EK.Smooth ∞ f)
    (hsolve : SmoothSolvability n k p) :
    ∃ s, Prescribed k p f s ∧ GeometricSolution k p f s ∞ ∧
      Ray s ∧ EK.Smooth ∞ s ∧ BoundaryRegular (body s) ∞ := by
  obtain ⟨s,hs,hr,hc⟩ := regular_from_smooth hk0 hk hp hpk hf he
    (hd.lower (by simp)) hsolve
  have hh : EK.Smooth ∞ s := by
    intro x hx
    apply contDiffAt_infty.mpr
    intro i
    have hu := hc (i+2) (by omega) (hd.lower (by simp)) (1/2) (by norm_num) (by norm_num)
    exact (hu _ hx).cont.of_le (by exact_mod_cast (show i ≤ i+2+1 by omega))
  have hn := hk0.trans hk
  exact ⟨s,hs,reconstruct hn hs (hh.lower (by simp)) (by simp)
    (fun x hx => by simpa using hh _ hx),hr,hh,smooth_boundary hn hs hh⟩

end PrescribedLp
