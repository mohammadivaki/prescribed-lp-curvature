import PrescribedLp.TraceDiagonal

/-! # Compactness of the orthonormal frame bundle of the unit sphere -/

open Filter Metric Topology Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp

variable {n : ℕ} {X : ℕ → Ambient n}

theorem frame_limit (hX : ∀ j, ‖X j‖ = 1)
    (e : ∀ j, OrthonormalBasis (Fin n) ℝ (tang (X j))) :
    ∃ (x : Ambient n) (b : OrthonormalBasis (Fin n) ℝ (tang x)) (w : ℕ → ℕ),
      ‖x‖ = 1 ∧ StrictMono w ∧ Tendsto (X ∘ w) atTop (𝓝 x) ∧ ∀ i,
        Tendsto (fun j => (e (w j) i : Ambient n)) atTop (𝓝 (b i : Ambient n)) := by
  let K := sphere (0:Ambient n) 1
  let z (j : ℕ) : K × (Fin n → K) :=
    (⟨X j,mem_sphere_zero_iff_norm.mpr (hX j)⟩,
      fun i => ⟨e j i,mem_sphere_zero_iff_norm.mpr ((e j).norm_eq_one i)⟩)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨⟨x,b⟩,_,w,hw,ht⟩ := isCompact_univ.tendsto_subseq (x:=z) fun _ => mem_univ _
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  have hc : Tendsto (X ∘ w) atTop (𝓝 x.val) :=
    (continuous_subtypeVal.tendsto _).comp ht.fst_nhds
  have hb (i : Fin n) : Tendsto (fun j => (e (w j) i : Ambient n)) atTop (𝓝 (b i).val) :=
    (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp ht.snd_nhds i)
  have he (i) : (b i).val ∈ tang x.val := by
    apply mem_tang.mpr
    apply tendsto_nhds_unique (hc.inner (𝕜:=ℝ) (hb i))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
      (mem_tang.mp (e (w j) i).prop).symm)
  let d (i : Fin n) : tang x.val := ⟨(b i).val,he i⟩
  have hd : Orthonormal ℝ d := by
    rw [orthonormal_iff_ite]
    intro i j
    apply tendsto_nhds_unique ((hb i).inner (𝕜:=ℝ) (hb j))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun l =>
      (orthonormal_iff_ite.mp (e (w l)).orthonormal i j).symm)
  have hspan := hd.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin,tang_dim hx])
  refine ⟨x.val,OrthonormalBasis.mk hd hspan.ge,w,hx,hw,hc,fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact hb i

end PrescribedLp
