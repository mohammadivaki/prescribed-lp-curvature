import PrescribedLp.IndexFour

/-! # The inverse formula following (3.4) -/
open Filter Metric Topology Set TauCeti Dynamics
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}
    {v e : C4 n α} {A : C4 n α →L[ℝ] C4 n α}
open scoped Manifold
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩


theorem shifted_unique (hn : 0 < n) {a : ℝ} (ha : 0 < a) {f u v : RoundSphere n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 2 v)
    (hu' : ∀ p, a * u p - Manifold.laplaceBeltrami (𝓡 n) u p = f p)
    (hv' : ∀ p, a * v p - Manifold.laplaceBeltrami (𝓡 n) v p = f p) : u = v := by
  have he (p) : Manifold.laplaceBeltrami (𝓡 n) (u-v) p = -(-a) * (u-v) p + 0 := by
    rw [Manifold.laplaceBeltrami_sub _ hu hv,Pi.sub_apply]
    linarith only [hu' p,hv' p]
  obtain ⟨c,hc⟩ := sphere_affine_eigen_constant hn
    (by linarith [Nat.cast_pos (α:=ℝ) |>.mpr hn] : -a < (n:ℝ)) (hu.sub hv) he
  have hc' : u-v = fun _ => c := funext hc
  ext p
  have h := he p
  rw [hc',Manifold.laplaceBeltrami_const,neg_neg,add_zero] at h
  exact sub_eq_zero.mp ((hc p).trans ((mul_eq_zero.mp h.symm).resolve_left ha.ne'))

/-- With c = 1/n the derivative is 2n times the inverse of nq−Δ.
The inverse acts on even C⁴ right hand sides. Uniqueness holds among
all C² solutions on the sphere. -/
theorem Problem.tilde_resolvent (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1) :
    ∃ B : C4 n α →L[ℝ] C4 n α, IsCompactOperator B ∧
      HasFDerivAt (tilde k q d) ((2 * n : ℝ) • B) e ∧
      ∀ w : C4 n α, ∀ u : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 2 u →
        ((∀ p, n * q * u p - Manifold.laplaceBeltrami (𝓡 n) u p =
          realize4 n α w p) ↔ u = restrictSphere (realize4 n α) (B w)) := by
  let T := fderiv ℝ (phi k q d 0) 0
  have hd : HasFDerivAt (phi k q d 0) T 0 := h.phi_differentiable.hasFDerivAt
  have ht := h.tilde_at_one he hd
  have hc : IsCompact (closure (phi k q d 0 '' ball 0 1)) := by
    apply (((compact_embed4 n h.alpha').isCompact_closure_image_ball 1).image
      h.continuous_at_zero_time).closure_of_subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨embed4 n α x,subset_closure ⟨_,hx,rfl⟩,rfl⟩
  have hc' := isCompact_closure_fderiv_image_of_isCompact zero_lt_one hc hd
  have hk : IsCompactOperator T :=
    (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
      ⟨_,hc',subset_closure⟩
  have hn : (0:ℝ) < n := by exact_mod_cast h.hn
  have hq : 0 < q := zero_lt_one.trans h.q_lower
  let B := (2 * n : ℝ)⁻¹ • T
  let j := restrictSphere (realize4 n α)
  have hj (w) : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (j w) :=
    sphere_smooth_of_contDiffAt (read_reg (embed4 n α w))
  refine ⟨B,hk.smul (2 * n : ℝ)⁻¹,?_,fun w u hu => ?_⟩
  · rw [show (2*n:ℝ) • B = T from smul_inv_smul₀ (by positivity) T]
    exact ht
  have hs (p) : n * q * j (B w) p - Manifold.laplaceBeltrami (𝓡 n) (j (B w)) p = j w p := by
    have H := h.tilde_eq_3_4 he ht w p
    change q * j (T w) p - 1 / (n:ℝ) * Manifold.laplaceBeltrami (𝓡 n) (j (T w)) p =
      (1 / (n:ℝ) * n + 1) * j w p at H
    change n * q * j ((2 * n : ℝ)⁻¹ • T w) p -
      Manifold.laplaceBeltrami (𝓡 n) (j ((2 * n : ℝ)⁻¹ • T w)) p = _
    rw [map_smul,Manifold.laplaceBeltrami_smul _ _ (hj _),Pi.smul_apply,smul_eq_mul]
    field_simp at H ⊢
    linarith only [H]
  exact ⟨fun h₁ => shifted_unique h.hn (mul_pos hn hq) hu (hj _) h₁ hs,fun e => e.symm ▸ hs⟩

end PrescribedLp.Spherical
