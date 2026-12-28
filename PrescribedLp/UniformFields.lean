import PrescribedLp.EquivalentNorm

/-! # Compactness of uniformly Lipschitz fields on the sphere -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Uniform

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

open BoundedContinuousFunction

theorem compact_fields {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y]
    {A : Set C(RoundSphere n,Y)} {L : ℝ} (hv : ∀ u ∈ A, ∀ x, ‖u x‖ ≤ M)
    (hl : ∀ u ∈ A, ∀ x y, dist (u x) (u y) ≤ L * dist x y) :
    IsCompact (closure A) := by
  let e : C(RoundSphere n,Y) ≃ᵢ (RoundSphere n →ᵇ Y) :=
    ContinuousMap.isometryEquivBoundedOfCompact _ _
  let B := e '' A
  have hc : Equicontinuous (fun f : B => (f.val : RoundSphere n → Y)) := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have hh : ContinuousAt (fun y : RoundSphere n => L * dist y x) x := by fun_prop
    have h₀ : L * dist x x < ε := by simpa
    filter_upwards [hh.eventually (gt_mem_nhds h₀)] with y hy
    rintro ⟨_,u,hu,rfl⟩
    rw [dist_comm]
    exact (hl u hu y x).trans_lt hy
  have hb : ∀ u : RoundSphere n →ᵇ Y, ∀ x, u ∈ B → u x ∈ closedBall 0 M := by
    rintro _ x ⟨u,hu,rfl⟩
    exact mem_closedBall_zero_iff.mpr (hv u hu x)
  have hk := arzela_ascoli (closedBall 0 M) (isCompact_closedBall _ _) B hb hc
  apply (hk.image e.symm.continuous).closure_of_subset
  exact fun u hu => ⟨e u,subset_closure (mem_image_of_mem _ hu),e.symm_apply_apply _⟩

theorem fifth_near {x : Ambient n} (h : SphereBound 5 s M) (hx : x ∈ outer n)
    (hm : m ≤ 5) : ‖iteratedFDeriv ℝ m s x‖ ≤ 32*M := by
  have hn := outer_ne hx
  have hp := norm_pos_iff.mpr hn
  have he := h.scale.norm (h.lower hm).smooth (point_ne (point x hn)) hp
  rw [point_mul,add_zero] at he
  rw [he]
  refine mul_le_mul ?_ (h.bound m hm _ (norm_sphere_point _)) (norm_nonneg _) (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) (inv_norm_le hx) m).trans
    ((pow_le_pow_right₀ (by norm_num) hm).trans (by norm_num))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]

theorem compact_derivatives {A : Set (C4 n α)} {F : C4 n α → C(RoundSphere n,Y)}
    {D : (Ambient n → ℝ) → Ambient n → Y}
    (hM : 0 ≤ M) (hA : ∀ u ∈ A, SphereBound 5 (realize4 n α u) M)
    (he : ∀ u, ∀ p : RoundSphere n, D (realize4 n α u) p = F u p)
    (hv : ∀ s : Ambient n → ℝ, SphereBound 5 s M → ∀ x, ‖x‖ = 1 → ‖D s x‖ ≤ M)
    (hd : ∀ s : Ambient n → ℝ, SphereBound 5 s M →
      ∀ x ∈ outer n, DifferentiableAt ℝ (D s) x ∧ ‖fderiv ℝ (D s) x‖ ≤ 32*M) :
    IsCompact (closure (F '' A)) := by
  apply compact_fields (M:=M) (L:=32*M)
  · rintro _ ⟨u,hu,rfl⟩ x
    rw [← he]
    exact hv _ (hA _ hu) _ (norm_sphere_point _)
  rintro _ ⟨u,hu,rfl⟩ x y
  have hh := sphere_difference (f:=D (realize4 n α u)) (α:=1) le_rfl
    (by positivity : 0 ≤ 4*M) (fun _ hz => (hv _ (hA _ hu) _ hz).trans (by linarith))
    (fun z hz => ⟨(hd _ (hA _ hu) z hz).1, (hd _ (hA _ hu) z hz).2.trans_eq (by ring)⟩) x y
  rw [he,he,NNReal.coe_one,Real.rpow_one,← dist_eq_norm,show 8*(4*M) = 32*M by ring] at hh
  exact hh

end PrescribedLp.Spherical
