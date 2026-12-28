import PrescribedLp.UniformSequence

/-! # Smooth maps on a compact family -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}

def pairL (Y Z : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Seq Y × Seq Z →L[ℝ] Seq (Y × Z) where
  toFun a := a.1.prodMk a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_prodMk

theorem pairL_apply (a : Seq Y × Seq Z) (t : K) : pairL Y Z a t = (a.1 t,a.2 t) := rfl

def apply (G : Y → Z) (a : Seq Y) : Seq Z := ContinuousMap.mkD (fun t => G (a t)) 0

theorem apply_smooth {a : Seq Y} {G : Y → Z} (h : ∀ t, ContDiffAt ℝ m G (a t)) :
    ContDiffAt ℝ m (apply G) a ∧ ∀ᶠ b in 𝓝 a, ∀ t, apply G b t = G (b t) := by
  let U := interior {y | ContDiffAt ℝ m G y}
  have hm (t : K) : a t ∈ U := mem_interior_iff_mem_nhds.mpr ((h t).eventually (by simp))
  have hd : ContDiffOn ℝ m G U := fun _ hy =>
    (show ContDiffAt ℝ m G _ from interior_subset hy).contDiffWithinAt
  have he : ∀ᶠ b in 𝓝 a, ∀ t, apply G b t = G (b t) := by
    filter_upwards [ContinuousMap.eventually_mapsTo (f:=a) isCompact_univ isOpen_interior
      (fun t _ => hm t)] with b hb t
    exact ContinuousMap.mkD_apply_of_continuous
      (hd.continuousOn.comp_continuous b.continuous fun z => hb (mem_univ z))
  exact ⟨ContinuousMap.contDiffAt_of_eventually_apply_eq m isOpen_interior hd hm he,he⟩

omit [NormedSpace ℝ Y] in
theorem all_near {a : Seq Y} {P : Y → Prop} (h : ∀ t, ∀ᶠ y in 𝓝 (a t), P y) :
    ∀ᶠ b in 𝓝 a, ∀ t, P (b t) := by
  have hm (t : K) : a t ∈ interior {y | P y} := mem_interior_iff_mem_nhds.mpr (h t)
  filter_upwards [ContinuousMap.eventually_mapsTo (f:=a) isCompact_univ isOpen_interior
    (fun t _ => hm t)] with b hb t
  exact interior_subset (hb (mem_univ t))

omit [NormedSpace ℝ Y] in
theorem approx (a : Seq Y) (t : K) :
    ∃ φ : ℕ → ℕ, Tendsto (fun j => a (idx (φ j))) atTop (𝓝 (a t)) := by
  have he : a t ∈ closure (range fun i => a (idx i)) := by
    exact denseRange_stoneCechUnit.induction_on
      (p:=fun z => a z ∈ closure (range fun i => a (idx i))) t
      (isClosed_closure.preimage a.continuous) (fun j => subset_closure (mem_range_self j))
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp he
  choose φ hφ using hu
  exact ⟨φ,hl.congr' (Eventually.of_forall fun j => (hφ j).symm)⟩

end PrescribedLp.Uniform
