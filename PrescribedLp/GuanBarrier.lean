import PrescribedLp.GuanDomain
import PrescribedLp.GuanEst
/-! # A fixed point with a uniform C² bound as p approaches one -/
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

theorem fixed_region (h : Problem k (exponent k p) (rootDatum k f) d)
    (hk : k < n) (hp : 1 < p) (hpp : p < k+1) (hf : Positive f) (hd : Smooth 4 f)
    (hD : 0 < D) (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ region n α D,
      phi k (exponent k p) d t u = u → u ∈ interior (region n α D)) :
    ∃ u ∈ region n α D, phi k (exponent k p) d 1 u = u := by
  obtain ⟨R,_,hi⟩ := h.degree_four hk hp hpp hf hd
  obtain ⟨B,_,hB⟩ := h.bound hp hpp hf hd
  have ha := admissible_of_apriori (H:=phi k (exponent k p) d)
    (h.phi_continuous (max R B)) (h.phi_compact _) (fun t ht w hw =>
      (hB t ht w hw).trans_le (le_max_right _ _))
  have hz : (0:C4 n α) ∈ interior (region n α D) :=
    interior_region (read_bound _) (by rwa [norm_zero])
  exact restrict_degree ha (hi _ (le_max_left _ _) 0 (left_mem_Icc.mpr zero_le_one)).2.1
    (closed_region n α D) hz (h.phi_initial_unique hk) hb

theorem fixed_auxiliary (h : Problem k (exponent k p) (rootDatum k f) d)
    (hg : Positive g) (he : ∀ x, ‖x‖ = 1 → rootDatum k f x = g x)
    (ht : t ∈ Icc (0:ℝ) 1) {u : C4 n α} (hu : phi k (exponent k p) d t u = u) :
    ∃ s, Ray s ∧ Smooth 4 s ∧ SymmetricData s ∧
      Auxiliary k 1 s (datum ((p-1)/k) (realize4 n α u) g t) s ∧
      ∀ x, ‖x‖ = 1 → Real.log (s x) = realize4 n α u x := by
  let s := lift (solution k (exponent k p) d t (embed4 n α u))
  have hs : Auxiliary k (exponent k p) s (blend (rootDatum k f) t) s :=
    h.fixed ht (h.fixed_phi ht hu)
  have heq := h.log_phi ht u
  rw [hu] at heq
  refine ⟨s,lift_ray _,(h.solution_aux ht _).2,h.even_solution ht _,⟨hs.1,hs.2.1,?_⟩,heq⟩
  intro x hx
  obtain ⟨r,hr,hpos,hF⟩ := hs.2.2 x hx
  refine ⟨r,hr,hpos,?_⟩
  have hl : Real.log (s x) = realize4 n α u x := heq x hx
  rw [hF,datum_eq hg ht hx,← hl,mul_comm _ (Real.log _),← Real.rpow_def_of_pos (hs.2.1 _ hx),
    exponent,Real.rpow_add_one (hs.2.1 _ hx).ne',Real.rpow_one,blend,he _ hx,blend]
  ring

theorem original (hk0 : 0 < k) (hk : k ≤ n) (hg : Positive g)
    (hd : Smooth 4 g) (he : SymmetricData g) :
    ∃ f, Positive f ∧ SymmetricData f ∧ Smooth 4 f ∧
      ∀ x, ‖x‖ = 1 → rootDatum k f x = g x := by
  refine ⟨fun x => g x ^ k / (n.choose k:ℝ),fun x hx =>
    div_pos (pow_pos (hg x hx) k) (choose_pos hk),fun x hx => by simp only [he x hx],
    fun x hx => ((hd x hx).pow k).div_const _,?_⟩
  intro x hx
  rw [rootDatum,mul_div_cancel₀ _ (choose_pos hk).ne',
    Real.pow_rpow_inv_natCast (hg x hx).le hk0.ne']

/-- For p = 1 + kc and cD ≤ 1, the C² norm of exp(cw) g_t is bounded
independently of D when ‖w‖_{C²} ≤ D. At a fixed point the trace estimate
at p = 1 then bounds ‖w‖_{C²} by a constant strictly smaller than D. -/
theorem branch (hk0 : 0 < k) (hk : k < n) (ha : 0 < a) (hM : 0 < M) :
    ∃ D b B A, 0 < D ∧ 0 < b ∧ 0 < B ∧ 0 < A ∧
      ∀ g : Ambient n → ℝ, Datum 2 g a M → SymmetricData g → Smooth 4 g →
      ∀ c : ℝ, 0 < c → c < 1 → c*D ≤ 1 →
      ∃ s w : Ambient n → ℝ, SphereBound 2 w D ∧ Smooth 4 s ∧ SymmetricData s ∧
        Datum 2 (datum c w g 1) b B ∧ Datum 2 s (1/A) A ∧
        Auxiliary k 1 s (datum c w g 1) s ∧ AuxiliaryEstimates s s A := by
  obtain ⟨b,B,hb,hB,hdata⟩ := datum_bound n ha hM
  obtain ⟨A,hA,hest⟩ := guan_estimate hk0 hk.le hb hB
  obtain ⟨N,hN,hl⟩ := log_bound n 2 (one_div_pos.mpr hA) A
  let D := N+1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,b,B,A,hD,hb,hB,hA,fun g hg he hd c hc hc' hcD => ?_⟩
  let p : ℝ := 1 + k*c
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hp : 1 < p := lt_add_of_pos_right _ (mul_pos hk' hc)
  have hpp : p < k+1 := by unfold p; linarith [mul_lt_mul_of_pos_left hc' hk']
  have hec : (p-1)/k = c := by unfold p; field_simp; ring
  obtain ⟨f,hf,hfe,hfd,hfg⟩ := original hk0 hk.le (hg.positive ha) hd he
  obtain ⟨hq,hq'⟩ := exponent_bounds hk0 hp hpp
  obtain ⟨α,hα,hα'⟩ := exists_between (zero_lt_one : (0:ℝ≥0) < 1)
  have hh : Smooth 4 (rootDatum k f) := rootDatum_smooth hk.le hf hfd
  obtain ⟨d,hrep⟩ := scalar_lift (α:=α) hα'.le (u:=rootDatum k f) (hh.lower (by norm_num))
  have h : Problem k (exponent k p) (rootDatum k f) d := ⟨hk0,hk.le,hq,hq',
    rootDatum_positive hk.le hf,fun x hx => by simp only [rootDatum,hfe x hx],hh,hrep,hα,hα'⟩
  have sol (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : C4 n α) (hu : u ∈ region n α D)
      (hfix : phi k (exponent k p) d t u = u) :
      ∃ s, Smooth 4 s ∧ SymmetricData s ∧
        Datum 2 (datum c (realize4 n α u) g t) b B ∧ Datum 2 s (1/A) A ∧
        Auxiliary k 1 s (datum c (realize4 n α u) g t) s ∧ AuxiliaryEstimates s s A ∧
        SphereBound 2 (realize4 n α u) N := by
    obtain ⟨s,hr,hs,he',hs',hu'⟩ := fixed_auxiliary h (hg.positive ha) hfg ht hfix
    rw [hec] at hs'
    have hD' := hdata g _ hg t ht c D hc.le hcD hu
    obtain ⟨hS,hE⟩ := hest _ s hD' hr hs he' hs'
    exact ⟨s,hs,he',hD',hS,hs',hE,same_bound (hl s hS) (lift_ray (embed4 n α u).val) hu'⟩
  obtain ⟨u,hu,hfix⟩ := fixed_region h hk hp hpp hf hfd hD (fun t ht u hu hfix => by
    obtain ⟨_,_,_,_,_,_,_,hu'⟩ := sol t ht u hu hfix
    exact interior_region hu' (lt_add_one _))
  obtain ⟨s,hs,he',h₁,h₂,h₃,h₄,_⟩ := sol 1 (right_mem_Icc.mpr zero_le_one) u hu hfix
  exact ⟨s,_,hu,hs,he',h₁,h₂,h₃,h₄⟩

end Guan

end PrescribedLp
