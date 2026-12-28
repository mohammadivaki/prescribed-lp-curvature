import PrescribedLp.HolderApprox
import PrescribedLp.Shifted
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Resolvent

/-! # Solvability of the linear equation on the unit sphere -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff Manifold
noncomputable section
namespace PrescribedLp.Spherical

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {α β : ℝ≥0} {n : ℕ} {u : ℕ → C2 n α} {M : ℝ}

/-- The bound at the larger exponent passes to the limit by pointwise
convergence of the three entries. -/
theorem lift_limit (h : β ≤ α) (hM : ∀ i, ‖u i‖ ≤ M) {v : C2 n β}
    (ht : Tendsto (fun i => inclusion h (u i)) atTop (𝓝 v)) :
    ∃ z : C2 n α, inclusion h z = v := by
  have he (p : RoundSphere n) : Tendsto (fun i => (u i).val p) atTop (𝓝 (v.val p)) := by
    have hc : Continuous (fun w : C2 n β => w.val p) :=
      (HolderSpace.evalCLM (α:=β) (Y:=Jet n) p).continuous.comp continuous_subtypeVal
    exact (hc.tendsto _).comp ht
  have hh : HolderWith M.toNNReal α v.val := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ => ?_)
    apply le_of_tendsto ((he p).dist (he q))
    refine Eventually.of_forall fun i => ?_
    apply ((u i).val.holderWith_nnnorm.dist_le _ _).trans
    exact mul_le_mul_of_nonneg_right ((hM i).trans (Real.le_coe_toNNReal _)) (by positivity)
  let z : H n α (Jet n) := HolderSpace.ofBoundedContinuousFunction v.val.toBoundedContinuousFunction
    hh.memHolder
  have hz : z ∈ space n α := (lift_ray v).valid (fun p => jet_at v p)
  exact ⟨⟨z,hz⟩,Subtype.ext (HolderSpace.ext fun _ => rfl)⟩

theorem bounded_subsequence (h : β < α) (hM : ∀ i, ‖u i‖ ≤ M) :
    ∃ z : C2 n α, ∃ w : ℕ → ℕ, StrictMono w ∧
      Tendsto (fun j => inclusion h.le (u (w j))) atTop (𝓝 (inclusion h.le z)) := by
  have hc := (inclusion_compact (n:=n) h).isCompact_closure_image_closedBall M
  obtain ⟨v,_,w,hw,ht⟩ := hc.tendsto_subseq
    (x:=fun j => inclusion h.le (u j)) (fun j =>
      subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hM j))))
  obtain ⟨z,rfl⟩ := lift_limit h.le (u:=u ∘ w) (fun j => hM (w j)) ht
  exact ⟨z,w,hw,ht⟩

theorem shifted_smooth (hα : α ≤ 1) (g : H n α ℝ)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (g : RoundSphere n → ℝ)) :
    ∃ v, shifted n α v = g := by
  let G : C^∞⟮𝓡 n, RoundSphere n; ℝ⟯ := ⟨g,hg⟩
  obtain ⟨f,hf⟩ := Manifold.SobolevH1.exists_smooth_sub_laplaceBeltrami_eq
    (t:=1) one_pos G
  obtain ⟨v,hv⟩ := smooth_lift hα (f:=f) (f.contMDiff.of_le (by simp))
  refine ⟨v,HolderSpace.ext fun p => ?_⟩
  rw [shifted_laplacian, show (value v : RoundSphere n → ℝ) = f from funext hv]
  have H := hf p
  rw [one_mul] at H
  exact H

theorem shifted_inclusion (h : β ≤ α) (u : C2 n α) (p : RoundSphere n) :
    shifted n β (inclusion h u) p = shifted n α u p := by
  rw [shifted_at,shifted_at,← lift_coe,← lift_coe,← second_coe,← second_coe,inclusion_lift]

/-- Smooth right-hand sides need not be dense for the norm of the
Hölder space. We use uniform bounds and pass to a smaller exponent. -/
theorem shifted_surjective (n : ℕ) (hα : 0 < α) (hα' : α < 1) :
    Function.Surjective (shifted n α) := by
  intro g
  obtain ⟨G,M,hM,hG,ht⟩ := holder_approximation hα'.le g
  choose v hv using fun j => shifted_smooth hα'.le (G j) (hG j)
  obtain ⟨C,hC,hb⟩ := (shifted_elliptic n α).bound hα hα'
  have hu (j) : ‖v j‖ ≤ C*M :=
    (hb (v j)).trans (mul_le_mul_of_nonneg_left ((congrArg norm (hv j)).le.trans (hM j)) hC.le)
  obtain ⟨z,w,hw,hz⟩ := bounded_subsequence hα hu
  refine ⟨z,HolderSpace.ext fun p => ?_⟩
  have hh : Tendsto (fun i => shifted n α (v (w i)) p) atTop (𝓝 (shifted n α z p)) := by
    have hc := ((HolderSpace.evalCLM (α:=0) (Y:=ℝ) p) ∘L shifted n 0).continuous
    have hh' : Tendsto (fun i => shifted n 0 (inclusion hα.le (v (w i))) p) atTop
        (𝓝 (shifted n 0 (inclusion hα.le z) p)) := (hc.tendsto _).comp hz
    simp only [shifted_inclusion] at hh'
    exact hh'
  simp only [hv] at hh
  exact tendsto_nhds_unique hh ((ht p).comp hw.tendsto_atTop)

/-- The inverse used in the continuity method for (3.3). -/
theorem Elliptic.invertible {T : Lin n α} (h : Elliptic T) (hα : 0 < α) (hα' : α < 1) :
    T.IsInvertible :=
  h.invertible_of hα hα' (shifted_elliptic n α) (shifted_surjective n hα hα')

end PrescribedLp.Spherical
