import PrescribedLp.EKMatrix

/-! # The interior estimate from supporting functions -/

open Filter Topology Metric Finset
open PaperLib.PDE (mongeAmpereHessian mongeAmpereHessian_apply)
open TauCeti.PDE.Prescribed

noncomputable section
namespace PrescribedLp.EK

variable {n : ℕ} {u : Ambient n → ℝ} {Ω : Set (Ambient n)}
    {x : Ambient n} {l L B : ℝ}

/-- The support touches from below at x. The frame and weights are frozen
at x throughout Ω. -/
def Touch (u : Ambient n → ℝ) (Ω : Set (Ambient n)) (x : Ambient n) (l L B : ℝ) : Prop :=
  ∃ (w : Fin (n+1) → ℝ) (e : Fin (n+1) → Ambient n) (h : Ambient n → ℝ),
    Orthonormal ℝ e ∧ (∀ i, l ≤ w i ∧ w i ≤ L) ∧ h x = test w e u x ∧
    (∀ y ∈ Ω, h y ≤ test w e u y) ∧
    (∀ y ∈ Ω, ContDiffAt ℝ 2 h y ∧ ‖fderiv ℝ h y‖ ≤ B) ∧
    ∀ v, ‖v‖ = 1 → -B ≤ quad h x v

theorem planes_of_touch (hΩ : IsOpen Ω) (hcv : Convex ℝ Ω)
    (hu : ContDiffOn ℝ 4 u Ω) (hl : 0 < l) (hlL : l ≤ L)
    (ht : ∀ x ∈ Ω, Touch u Ω x l L B) :
    ∃ a, PlaneInequalities Ω u a l L B B := by
  unfold Touch at ht
  choose! w e h hte using ht
  refine ⟨fun x => coeff (w x) (e x), fun _ _ => coeff_symm _ _, ⟨hl,hlL,?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨he,hw,_⟩ := hte x hx
    exact ⟨coeff_lower he (fun i => (hw i).1), coeff_upper he fun i => by
      rw [abs_of_pos (hl.trans_le (hw i).1)]
      exact (hw i).2⟩
  · intro x hx y hy
    obtain ⟨_,_,he,hh,hc,_⟩ := hte x hx
    rw [Matrix.mul_sub,Matrix.trace_sub,coeff_trace,coeff_trace,← he,dist_eq_norm]
    have hb := hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hc z hz).1.differentiableAt (by simp)) (fun z hz => (hc z hz).2) hy hx
    exact (sub_le_sub_left (hh y hy) _).trans ((Real.le_norm_self _).trans hb)
  · intro x hx v hv
    obtain ⟨_,_,he,hh,hc,hb⟩ := hte x hx
    have hu' := hu.contDiffAt (hΩ.mem_nhds hx)
    have hne : ∀ᶠ t in 𝓝 (0:ℝ), line x v t ∈ Ω :=
      (line_deriv x v 0).continuousAt.eventually (by simpa using hΩ.mem_nhds hx)
    have ht' := Trace.second_le_of_touch (line_reg (hc x hx).1 v)
      (line_reg (test_reg hu' (w x) (e x)) v)
      (hne.mono fun t ht => hh _ ht) (by simpa using he)
    rw [line_second (hc x hx).1, line_second (test_reg hu' _ _), quad_test hu',
      ← coeff_contract] at ht'
    exact (hb v hv).trans ht'

/-- The Hölder constants are independent of the domain, the solution,
and the supporting functions. -/
theorem uniform_interior (n : ℕ) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C ∧
      ∀ {Ω : Set (Ambient n)}, IsOpen Ω → Convex ℝ Ω →
      ∀ {u : Ambient n → ℝ} {B M : ℝ}, 0 ≤ B → 0 ≤ M →
      ContDiffOn ℝ 4 u Ω →
      (∀ x ∈ Ω, Touch u Ω x l L B) →
      (∀ x ∈ Ω, ∀ v, |quad u x v| ≤ M * ‖v‖ ^ 2) →
      ∀ {x₀ y : Ambient n} {R : ℝ}, 0 < R → closedBall x₀ R ⊆ Ω → y ∈ ball x₀ R →
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x₀‖ ≤
          C * (dist y x₀ / R) ^ γ * (M + B * R + B * R ^ 2) := by
  obtain ⟨γ,C,hγ,hγ',hC,h⟩ := exists_evansKrylov_interior_holder
    (Nat.succ_pos n) (inv_pos.mpr (hl.trans_le hlL)) (inv_anti₀ hl hlL)
  refine ⟨γ,C,hγ,hγ',hC,?_⟩
  intro Ω hΩ hcv u B M hB hM hu ht hm
  obtain ⟨a,ha⟩ := planes_of_touch hΩ hcv hu hl hlL ht
  simp only [inv_inv] at h
  exact h hΩ hB hB hM hu ha hm

end PrescribedLp.EK
