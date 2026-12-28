import PrescribedLp.GradientShape

/-!
# Regularity of the boundary

The normal parametrization uses one derivative of the support function.
A local defining function recovers this derivative. Its gradient is the
inverse of the extended normal parametrization.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient

variable {n k ℓ : ℕ} {x y z : Ambient n} {s f : Ambient n → ℝ} {p : ℝ} {N : Ambient n → Ambient n}

def defining (s : Ambient n → ℝ) (N : Ambient n → Ambient n) (y : Ambient n) :=
  ⟪N y,y⟫ - extend s (N y) - (‖N y‖ ^ 2 - 1) ^ 2 * (1 / 4)

theorem defining_deriv (he : chart s (N y) = y) (hd : DifferentiableAt ℝ N y)
    (hs : DifferentiableAt ℝ (extend s) (N y)) :
    HasFDerivAt (defining s N) (innerSL ℝ (N y)) y := by
  have h₁ := hd.hasFDerivAt.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y)
  have h₂ := hs.hasFDerivAt.comp y hd.hasFDerivAt
  have h₃ := (((hd.hasFDerivAt.norm_sq.sub_const 1).pow 2).mul_const (1 / 4))
  refine ((h₁.fun_sub h₂).fun_sub h₃).congr_fderiv ?_
  ext v
  simp [fderivInnerCLM_apply,innerSL_apply_apply]
  have hw : ⟪fderiv ℝ N y v,y⟫ = fderiv ℝ (extend s) (N y) (fderiv ℝ N y v) +
      (‖N y‖ ^ 2 - 1) * ⟪N y,fderiv ℝ N y v⟫ := by
    conv_lhs => rhs; rw [← he]
    rw [real_inner_comm,chart,inner_add_left,real_inner_smul_left,X,inner_gradient_left]
  rw [hw]
  ring

theorem defining_zero (he : chart s (N y) = y) (hs : ContDiffAt ℝ 3 (extend s) (N y)) :
    defining s N y = 0 ↔ ‖N y‖ = 1 := by
  have hh : ⟪N y,y⟫ = extend s (N y) + (‖N y‖ ^ 2 - 1) * ‖N y‖ ^ 2 := by
    conv_lhs => rhs; rw [← he]
    rw [real_inner_comm,chart,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      X,radial (extend_homogeneous _) hs]
  have hh' : defining s N y = (‖N y‖ ^ 2 - 1) * ((3 * ‖N y‖ ^ 2 + 1)/4) := by
    rw [defining,hh]
    ring
  rw [hh',mul_eq_zero,or_iff_left (by positivity : (3 * ‖N y‖ ^ 2 + 1)/4 ≠ 0)]
  constructor
  · intro h
    nlinarith [norm_nonneg (N y)]
  · intro h
    rw [h,one_pow,sub_self]

/-- A nonvanishing differential of a local defining function at each
boundary point, with the same order of differentiability as the support. -/
def BoundaryRegular (K : Set (Ambient n)) (m : WithTop ℕ∞) : Prop :=
  ∀ y ∈ frontier K, ∃ d : Ambient n → ℝ, ContDiffAt ℝ m d y ∧
    fderiv ℝ d y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, z ∈ frontier K ↔ d z = 0

theorem defining_near (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (hℓ : ℓ ≠ 0) (hN : LocalGauss (body s) (X s x) x N ℓ)
    (he : ∀ᶠ z in 𝓝 (X s x), chart s (N z) = z) :
    ∀ᶠ z in 𝓝 (X s x), HasFDerivAt (defining s N) (innerSL ℝ (N z)) z ∧
        (z ∈ frontier (body s) ↔ defining s N z = 0) := by
  have hh : ContDiffAt ℝ 3 (extend s) (N (X s x)) := by
    rw [hN.1]
    exact extend_regular hx hs
  have hu := hN.2.1.continuousAt.eventually (hh.eventually (by norm_num))
  filter_upwards [he,hu,hN.2.2.2.1,hN.2.1.eventually (by simp)] with z hz hu' hmem hreg
  exact ⟨defining_deriv hz (hreg.differentiableAt (by exact_mod_cast hℓ))
    (hu'.differentiableAt (by norm_num)), hmem.trans (defining_zero hz hu').symm⟩

theorem defining_regular (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x)
    (hℓ : ℓ ≠ 0) (hN : LocalGauss (body s) (X s x) x N ℓ)
    (he : ∀ᶠ z in 𝓝 (X s x), chart s (N z) = z) :
    ContDiffAt ℝ (ℓ+1) (defining s N) (X s x) ∧ fderiv ℝ (defining s N) (X s x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (X s x), z ∈ frontier (body s) ↔ defining s N z = 0 := by
  have hu := defining_near hx hs hℓ hN he
  refine ⟨?_,?_,hu.mono fun _ h => h.2⟩
  · rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨(innerSL ℝ) ∘ N, ⟨_,hu, fun z hz => hz.1⟩, ?_⟩
    exact (innerSL ℝ).contDiff.contDiffAt.comp _ hN.2.1
  · rw [hu.self_of_nhds.1.fderiv,hN.1]
    intro h
    have hh := DFunLike.congr_fun h x
    simp [hx] at hh

theorem boundary_regular (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hℓ : ℓ ≠ 0)
    (hreg : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ (ℓ+1) s z) :
    BoundaryRegular (body s) (ℓ+1) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (frontier_iff hn hp hs).mp hy
  obtain ⟨N,hN,he⟩ := local_inverse_exists hn hp hs hx (m := ℓ)
    (by exact_mod_cast hℓ) (hreg _ hx)
  exact ⟨_,defining_regular hx (hs _ hx) hℓ hN he⟩

end PrescribedLp.Gradient

