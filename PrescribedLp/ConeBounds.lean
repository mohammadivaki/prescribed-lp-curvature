import PrescribedLp.ConeGradient
import PrescribedLp.ConeTrace

/-! # The estimates in Remark 2.4, independent of the speed -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000

theorem concave_speed_bounds (hn : 0 < n) (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < m) (hM : 0 < M) (hL : 0 ≤ L) :
    ∃ C, 0 < C ∧ ∀ (F : (Fin n → ℝ) → ℝ), ConcaveSpeed F →
      ∀ b s : Ambient n → ℝ, (∀ x, ‖x‖ = 1 → m ≤ b x ∧ b x ≤ M) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 b x) → DataBound b L →
      (∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y) →
      (∀ x, ‖x‖ = 1 → ContDiffAt ℝ 4 s x) → SpeedEquation F p b s →
      ∀ x, ‖x‖ = 1 → 1/C ≤ s x ∧ s x ≤ C ∧ ‖tangential s x‖ ≤ C ∧
        ∀ v, ‖v‖ = 1 → ⟪x,v⟫ = 0 → |second s x v| ≤ C := by
  let B := beta (p+1) 1 p L
  let D := coefficient n p (n*L)
  let a := lower n m (1-p) D B p
  let U := upper n M (1-p) D B p
  let T := upperTrace n M (1-p) D B p
  have hB : 0 < B := (by norm_num : (0:ℝ) < 2).trans_le
    (beta_ge_two (by norm_num; linarith) hp)
  have hD : 0 ≤ D := coefficient_nonneg n hp (mul_nonneg (Nat.cast_nonneg n) hL)
  have ha : 0 < a := lower_pos n _ _ _ _ hm
  have hU : 0 < U := upper_pos n _ _ _ _ hM
  let C := max (max U T) (max (Real.sqrt B * U) (1/a))
  have hUC : U ≤ C := le_max_of_le_left (le_max_left _ _)
  have hTC : T ≤ C := le_max_of_le_left (le_max_right _ _)
  have hGC : Real.sqrt B * U ≤ C := le_max_of_le_right (le_max_left _ _)
  have haC : 1/a ≤ C := le_max_of_le_right (le_max_right _ _)
  have hC := hU.trans_le hUC
  refine ⟨C,hC,?_⟩
  intro F hc b s h₀ hb hder ho hh h
  have hb' : Positive b := fun _ hx => hm.trans_le (h₀ _ hx).1
  have hs (z) (hz : ‖z‖ = 1) := (hh z hz).of_le (m:=3) (by norm_num)
  obtain ⟨y,hy,hmax⟩ := exists_max_total hs
  obtain ⟨u,hu,hmin⟩ := sphere_min h.regular.1
  obtain ⟨v,hv,hmax'⟩ := sphere_max h.regular.1
  have htr := h.trace_bound hc hp ho hh hy hmax (hb _ hy) (hb' _ hy) hder
  have hcw := ChouWang.lemma_2_1 (h.radiusBounds hn (L := total s y)
    fun w hw _ hr => (total_eq hw ho (hs _ hw) hr).symm.le.trans (hmax _ hw))
    h.regular.1 h.even hu hv (h.positive _ hu) hmin hmax'
  have hg {R : ℝ} := h.gradient_bound (R:=R) hc hp hp' ho hs hb hb' hder
  have hg' := hg hmax' _ hy
  rw [norm_gradient_sq ho (hs _ hy) hy] at hg'
  obtain ⟨h₁,h₂⟩ := h.height hc hu hv hmin hmax'
  obtain ⟨hl,hu',ht⟩ := Trace.bounds (h.positive _ hu) (hmin _ hy) (hmax' _ hy)
    hD hB.le hp hp'.le (sub_pos.mpr hp') hm ((h₀ _ hv).1.trans h₂)
    (h₁.trans (h₀ _ hu).2) hcw hg' htr
  have hR (z) (hz : ‖z‖ = 1) : s z ≤ U := (hmax' _ hz).trans hu'
  intro z hz
  have hsu := (hR _ hz).trans hUC
  have hsp := h.positive _ hz
  refine ⟨((div_le_iff₀ hC).mpr ((div_le_iff₀ ha).mp haC |>.trans_eq
    (mul_comm _ _))).trans (hl.trans (hmin _ hz)),hsu,?_,?_⟩
  · exact (gradient_upper hU hB hp hz ho (hs _ hz) hsp (hR _ hz) (hg hR _ hz)).trans hGC
  intro w hw hzw
  have hw' := (hmax _ hz).trans (ht.trans hTC)
  obtain ⟨r,hr,hpos,_⟩ := h.equation _ hz
  rw [total_eq hz ho (hs _ hz) hr] at hw'
  have hlow := (hpos _).trans_le (hr.first_le hn hz hw hzw)
  have hhigh := (hr.le_trace hn (fun i => (hpos i).le) hw hzw).trans hw'
  unfold radiiForm at hlow hhigh
  unfold second
  exact abs_le.mpr ⟨by linarith only [hlow,hsu],by linarith only [hhigh,hsp]⟩

end PrescribedLp
