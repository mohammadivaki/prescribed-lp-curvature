import PrescribedLp.SmoothJets
import PrescribedLp.GradientHolder

/-! # Uniform Hölder estimates near a compact set -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


abbrev Endom (n : ℕ) := Ambient n →L[ℝ] Ambient n

theorem dist_zero_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → Y) (x y : E) :
    dist (iteratedFDeriv ℝ 0 g x) (iteratedFDeriv ℝ 0 g y) = dist (g x) (g y) := by
  rw [iteratedFDeriv_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E Y).symm.isometry.dist_eq _ _

theorem compact_holder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Y} {K : Set E} (hc : IsCompact K)
    (hg : ∀ x ∈ K, HolderRegularAt 0 β g x) :
    ∃ C : ℝ≥0, K ×ˢ K ⊆ interior {z : E × E | dist (g z.1) (g z.2) ≤ (C:ℝ) * dist z.1 z.2 ^ (β:ℝ)} := by
  let U (C : ℝ≥0) := interior {z : E × E | dist (g z.1) (g z.2) ≤ (C:ℝ) * dist z.1 z.2 ^ (β:ℝ)}
  have hm : Monotone U := fun _ _ hab => interior_mono fun z hz =>
    le_trans hz (mul_le_mul_of_nonneg_right (show (_:ℝ) ≤ _ from hab)
      (Real.rpow_nonneg dist_nonneg _))
  apply (hc.prod hc).elim_directed_cover U (fun _ => isOpen_interior) _ hm.directed_le
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  apply mem_iUnion.mpr
  by_cases he : x = y
  · subst y
    obtain ⟨C,hC,V,hV,hv⟩ := (hg x hx).holder
    refine ⟨⟨C,hC⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (prod_mem_nhds hV hV)
      fun ⟨a,b⟩ h => by
        change dist (g a) (g b) ≤ C * dist a b ^ (β:ℝ)
        simpa only [dist_zero_jet] using hv a h.1 b h.2
  · let d := dist x y ^ (β:ℝ)
    have hd : 0 < d := Real.rpow_pos_of_pos (dist_pos.mpr he) _
    let C : ℝ≥0 := ⟨dist (g x) (g y) / d + 1,by positivity⟩
    have hlt : dist (g x) (g y) < (C:ℝ) * d := by
      change _ < (_ / d + 1) * d
      rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
      exact lt_add_of_pos_right _ hd
    have h₁ : ContinuousAt (fun z : E × E => dist (g z.1) (g z.2)) (x,y) :=
      ((hg x hx).cont.continuousAt.comp continuousAt_fst).dist
        ((hg y hy).cont.continuousAt.comp continuousAt_snd)
    have h₂ : ContinuousAt (fun z : E × E => (C:ℝ) * dist z.1 z.2 ^ (β:ℝ)) (x,y) :=
      continuousAt_const.mul ((continuousAt_fst.dist continuousAt_snd).rpow_const
        (Or.inr β.2))
    exact ⟨C,mem_interior_iff_mem_nhds.mpr
      (show ∀ᶠ z : E × E in 𝓝 (x,y), dist (g z.1) (g z.2) ≤ (C:ℝ) * dist z.1 z.2 ^ (β:ℝ)
        from (h₁.eventually_lt h₂ hlt).mono fun _ hz => hz.le)⟩

set_option maxHeartbeats 440000

theorem sphere_holder (hf : ∀ x : Ambient n, ‖x‖ = 1 → HolderRegularAt 0 (β:ℝ) f x) :
    ∃ C : ℝ≥0, HolderOnWith C β f (sphere 0 1) := by
  obtain ⟨C,hC⟩ := compact_holder (isCompact_sphere (0:Ambient n) 1) (g:=f) (β:=β)
    (fun _ hx => hf _ (mem_sphere_zero_iff_norm.mp hx))
  refine ⟨C,HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  have hh := interior_subset (hC (a:=(x,y)) ⟨hx,hy⟩)
  exact hh

theorem near_identity_holder (hf : ∀ x : Ambient n, ‖x‖ = 1 → HolderRegularAt 0 (β:ℝ) f x) :
    ∃ (C : ℝ≥0) (U : Set (Endom n)), U ∈ 𝓝 1 ∧ ∀ R ∈ U, ∀ S ∈ U,
      ∀ p q : RoundSphere n, dist (f (R p)) (f (S q)) ≤ (C:ℝ) * dist (R p) (S q) ^ (β:ℝ) := by
  obtain ⟨C,hC⟩ := compact_holder (isCompact_sphere (0:Ambient n) 1) (g:=f) (β:=β)
    (fun _ hx => hf _ (mem_sphere_zero_iff_norm.mp hx))
  let V := interior {z : Ambient n × Ambient n |
    dist (f z.1) (f z.2) ≤ (C:ℝ) * dist z.1 z.2 ^ (β:ℝ)}
  let F (z : (Endom n × Endom n) × RoundSphere n × RoundSphere n) :=
    (z.1.1 z.2.1.val,z.1.2 z.2.2.val)
  have hc : Continuous F :=
    (continuous_fst.fst.clm_apply continuous_snd.fst.subtypeVal).prodMk
      (continuous_fst.snd.clm_apply continuous_snd.snd.subtypeVal)
  have hh : ∀ᶠ RS in 𝓝 ((1,1) : Endom n × Endom n),
      ∀ pq ∈ (univ : Set (RoundSphere n × RoundSphere n)), F (RS,pq) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun pq _ =>
      hc.continuousAt.eventually (isOpen_interior.eventually_mem
        (hC (show F ((1,1),pq) ∈ _ from ⟨pq.1.prop,pq.2.prop⟩))))
  rw [nhds_prod_eq] at hh
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hh
  refine ⟨C,A ∩ B,inter_mem hA hB,?_⟩
  intro R hR S hS p q
  have hv : F ((R,S),p,q) ∈ V := hAB (a:=(R,S)) ⟨hR.1,hS.2⟩ (p,q) trivial
  exact interior_subset hv

end PrescribedLp.Spherical
