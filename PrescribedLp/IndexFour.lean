import PrescribedLp.Equation34
import PrescribedLp.IndexFromLocal
import PrescribedLp.PhiEstimates

/-! # The degree calculation for Theorem 1.1 -/
open Filter Metric Topology Set TauCeti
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

theorem Problem.tilde_expanding (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1)
    (hd : HasFDerivAt (tilde k q d) A e) : ExpandingLine A e (2/q) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have he' : (1/(n:ℝ)) * n + 1 = 2 := by rw [one_div,inv_mul_cancel₀ hn.ne',one_add_one_eq_two]
  have hc : q < (1/(n:ℝ)) * n + 1 := h.q_upper.trans_eq he'.symm
  have hj : Function.Injective (restrictSphere (realize4 n α)) :=
    fun _ _ heq => realize4_inj (congrFun heq)
  have hl := expandingLine_of_eq_3_4 h.hn (by positivity) h.q_lower hc
    (restrictSphere (realize4 n α)) hj (fun w => sphere_smooth_of_contDiffAt
      (read_reg (embed4 n α w))) he (h.tilde_eq_3_4 he hd)
  rw [he'] at hl
  exact hl

theorem Problem.continuous_at_zero_time (h : Problem k q g d) :
    Continuous (liftHomotopy k q d 0) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  exact (h.lift_continuous 0 (left_mem_Icc.mpr zero_le_one) w).comp
    (f:=fun y => ((0:ℝ),y)) (x:=w) (continuousAt_const.prodMk_nhds continuousAt_id)

/-- Nondegeneracy and the unique eigenvalue above one counted with
algebraic multiplicity. -/
theorem Problem.tilde_spectrum (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1)
    (hd : HasFDerivAt (tilde k q d) A e) :
    Function.Bijective (fun w => w - A w) ∧ 1 < 2/q ∧
      Module.finrank ℝ (Module.End.genEigenspace (A : Module.End ℝ (C4 n α)) (2/q) ⊤) = 1 ∧
        ∀ x ≠ 0, ∀ a : ℝ, 1 ≤ a → A x = a • x → a = 2/q := by
  have ha := h.phi_differentiable.hasFDerivAt
  have hA := (h.tilde_at_one he ha).unique hd
  rw [hA] at ha
  have hc : IsCompact (closure (phi k q d 0 '' ball 0 1)) := by
    apply (((compact_embed4 n h.alpha').isCompact_closure_image_ball 1).image
      h.continuous_at_zero_time).closure_of_subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨embed4 n α x,subset_closure ⟨_,hx,rfl⟩,rfl⟩
  exact (h.tilde_expanding he hd).nondegenerate zero_lt_one hc ha

theorem Problem.conjugate_degree (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ,
      Dynamics.leraySchauderIndex (phi k q d 0) (ball 0 r) =
        Dynamics.leraySchauderIndex (tilde k q d) (ball e r) ∧
      Dynamics.leraySchauderIndex (tilde k q d) (ball e r) = -1 := by
  have hd := h.phi_differentiable.hasFDerivAt
  have ht := h.tilde_at_one he hd
  have hu : ∀ᶠ u in 𝓝 e, ContinuousAt (comp4 Real.log) u :=
    ((at_one he).near isOpen_Ioi).mono fun _ hv =>
      (hv.differentiable h.alpha'.le isOpen_Ioi log4_smooth).continuousAt
  exact local_degrees (compact_embed4 n h.alpha') h.continuous_at_zero_time rfl
    h.phi_zero hd (h.tilde_expanding he ht) (exp4_zero h.alpha'.le he)
    (log4_one h.alpha'.le he) (exp4_continuous n h.alpha'.le) hu
    (exp4_deriv n h.alpha'.le) (log4_deriv h.alpha'.le he)

variable {p : ℝ} {f : Ambient n → ℝ}

/-- The Leray–Schauder degree is −1 at each t on every sufficiently large open C⁴ ball. -/
theorem Problem.degree_four (h : Problem k (exponent k p) (rootDatum k f) d) (hk : k < n)
    (hp : 1 < p) (hpp : p < k + 1) (hf : Positive f) (hd : EK.Smooth 4 f) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ t ∈ Icc (0:ℝ) 1,
      (∀ w ∈ frontier (ball 0 R), phi k (exponent k p) d t w ≠ w) ∧
      Dynamics.leraySchauderIndex (phi k (exponent k p) d t) (ball 0 R) = -1 ∧
        ∃ w ∈ ball (0:C4 n α) R, phi k (exponent k p) d t w = w := by
  obtain ⟨e,he⟩ := unit_four n h.alpha'.le
  obtain ⟨δ,hδ,hi⟩ := h.conjugate_degree (e:=e) he
  refine index_from_local h.phi_continuous h.phi_compact (h.bound hp hpp hf hd)
    (h.phi_initial_unique hk) ?_
  exact ⟨δ,hδ,fun r hr => (hi r hr).1.trans (hi r hr).2⟩

theorem Problem.even_fixed (h : Problem k (exponent k p) (rootDatum k f) d) (hk : k < n)
    (hp : 1 < p) (hpp : p < k + 1) (hf : Positive f) (hd : EK.Smooth 4 f) :
    ∃ w, homotopy k (exponent k p) d 1 w = w := by
  obtain ⟨R,_,hi⟩ := h.degree_four hk hp hpp hf hd
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨_,_,u,_,hu⟩ := hi R le_rfl _ ht
  exact ⟨embed4 n α u,h.fixed_phi ht hu⟩

end PrescribedLp.Spherical
