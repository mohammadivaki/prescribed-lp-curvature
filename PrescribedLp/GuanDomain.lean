import PrescribedLp.GuanData
import PrescribedLp.IndexFour

/-! # Restriction of the degree to a bound in C² -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace EK Spherical PrescribedLp.Uniform

variable {n k m : ℕ} {a M N c B D p q t : ℝ} {f s g w : Ambient n → ℝ}
    {α : ℝ≥0} {d : H n α ℝ}
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 2200

namespace Guan
open Dynamics

theorem restrict_degree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → E → E} {U K : Set E} (ha : IsCompactAdmissibleHomotopyOn H U)
    (hi : leraySchauderIndex (H 0) U = -1)
    (hK : IsClosed K) (h0 : (0:E) ∈ interior K)
    (hu : ∀ x, H 0 x = x → x = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, H t x = x → x ∈ interior K) :
    ∃ x ∈ K, H 1 x = x := by
  let V := U ∩ interior K
  have huv : V ⊆ U := inter_subset_left
  have hv : IsOpen V := ha.1.inter isOpen_interior
  have ha' : IsCompactAdmissibleHomotopyOn H V := by
    have hs : Icc (0:ℝ) 1 ×ˢ V ⊆ Icc (0:ℝ) 1 ×ˢ U := Set.prod_mono Subset.rfl huv
    refine ⟨hv,ha.2.1.mono hs,ha.2.2.1.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono hs)),?_⟩
    have he : {x ∈ V | ∃ t ∈ Icc (0:ℝ) 1, H t x = x} =
        {x ∈ U | ∃ t ∈ Icc (0:ℝ) 1, H t x = x} ∩ K := by
      ext x
      constructor
      · rintro ⟨⟨hx,hx'⟩,ht⟩
        exact ⟨⟨hx,ht⟩,interior_subset hx'⟩
      rintro ⟨⟨hx,t,ht,he⟩,hx'⟩
      exact ⟨⟨hx,hb t ht x hx' he⟩,t,ht,he⟩
    rw [he]
    exact ha.2.2.2.inter_right hK
  have he : {x ∈ U | H 0 x = x} ⊆ V :=
    fun x hx => ⟨hx.1,(hu x hx.2).symm ▸ h0⟩
  have hd := leraySchauderIndex_excision (ha.at_mem (left_mem_Icc.mpr zero_le_one)) hv huv he
  have h₁ := (leraySchauderIndex_homotopy ha').symm.trans (hd.symm.trans hi)
  obtain ⟨x,hx,hx'⟩ := exists_fixedPoint_of_leraySchauderIndex_ne_zero
    (ha'.at_mem (right_mem_Icc.mpr zero_le_one)) (by rw [h₁]; norm_num)
  exact ⟨x,interior_subset hx.2,hx'⟩

def region (n : ℕ) (α : ℝ≥0) (D : ℝ) :=
  {u : C4 n α | SphereBound 2 (realize4 n α u) D}

theorem read_bound (u : C4 n α) : SphereBound 2 (realize4 n α u) ‖u‖ :=
  (show SphereBound 4 (realize4 n α u) ‖u‖ from read4_bound (asJet u)).lower (by decide)

theorem enlarge {u v : C4 n α} (hu : u ∈ region n α D) :
    v ∈ region n α (D + dist v u) := by
  have h := Uniform.SphereBound.plus hu (read_bound (v-u))
  rw [← map_add,add_comm,sub_add_cancel,← dist_eq_norm] at h
  exact h

theorem interior_region {u : C4 n α} (hu : u ∈ region n α B) (h : B < D) :
    u ∈ interior (region n α D) := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨D-B,sub_pos.mpr h,?_⟩)
  intro v hv
  have H : SphereBound 2 (realize4 n α v) (B + dist v u) := enlarge hu
  exact ⟨H.scale,H.smooth,fun i hi x hx => (H.bound i hi x hx).trans
    (by linarith only [mem_ball.mp hv])⟩

theorem closed_region (n : ℕ) (α : ℝ≥0) (D : ℝ) : IsClosed (region n α D) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu hv
  refine ⟨(read_bound v).scale,(read_bound v).smooth,fun i hi x hx => ?_⟩
  have ht := (tendsto_const_nhds (x:=D)).add ((tendsto_const_nhds (x:=v)).dist hv)
  rw [dist_self,add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun j =>
    (show SphereBound 2 (realize4 n α v) _ from enlarge (hu j)).bound i hi x hx)

end Guan

end PrescribedLp
