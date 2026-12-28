import PrescribedLp.JointBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Bounds for a smooth change of the dependent variable -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Uniform

variable {n m k : ℕ} {α : ℝ≥0} {s f g : Ambient n → ℝ} {a M p q t : ℝ}
    {d : H n α ℝ}
set_option maxHeartbeats 650000

theorem scalar_composition_bound (n m : ℕ) {φ : ℝ → ℝ} {K U : Set ℝ}
    (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U)
    (hd : ∀ x ∈ U, ContDiffAt ℝ m φ x) (M : ℝ) :
    ∃ B, 0 < B ∧ ∀ s : Ambient n → ℝ, SphereBound m s M →
      (∀ x, ‖x‖ = 1 → s x ∈ K) → SphereBound m (φ ∘ s) B := by
  have hc : IsCompact ({(0:ℝ)} ×ˢ K) := isCompact_singleton.prod hk
  let F (z : ℝ × ℝ) := φ z.2
  obtain ⟨C,hC,hb⟩ := uniform_partials (m:=m) (F:=F) hc
    (fun z hz => (hd z.2 (hku hz.2)).comp z contDiffAt_snd)
  let D := max 1 M
  have hD : 1 ≤ D := le_max_left _ _
  have hD' := zero_lt_one.trans_le hD
  have hB := Nat.factorial_pos m
  refine ⟨m.factorial * C * D^m,by positivity,fun s hs hr => ?_⟩
  let V := ({0}ᶜ : Set (Ambient n))
  have hv : IsOpen V := isClosed_singleton.isOpen_compl
  have hm : MapsTo s V U := fun x hx => hku (by rw [hs.same hx]; exact hr _ (norm_sphere_point _))
  refine ⟨fun r h y hy => ?_,fun y hy => (hd _ (hm hy)).comp _ (hs.smooth _ hy),?_⟩
  · simp only [Function.comp_apply,hs.scale r h y hy,pow_zero,one_smul]
  intro j hj x hx
  have h₀ : x ∈ V := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hc' : ContDiffOn ℝ m φ U := fun y hy => (hd _ hy).contDiffWithinAt
  have hs' : ContDiffOn ℝ m s V := fun y hy => (hs.smooth _ hy).contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen j hv h₀]
  refine (norm_iteratedFDerivWithin_comp_le (C:=C) (D:=D) hc' hs'
    (by exact_mod_cast hj) ho.uniqueDiffOn hv.uniqueDiffOn hm h₀ ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ho (hm h₀)]
    exact hb (0,s x) ⟨rfl,hr _ hx⟩ i (hi.trans hj)
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen i hv h₀]
    exact (hs.bound i (hi'.trans hj) x hx).trans ((le_max_right _ M).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC.le)
      (pow_le_pow_right₀ hD hj) (by positivity) (by positivity)

theorem log_bound (n m : ℕ) (ha : 0 < a) (M : ℝ) :
    ∃ B, 0 < B ∧ ∀ s : Ambient n → ℝ, Datum m s a M → SphereBound m (Real.log ∘ s) B := by
  obtain ⟨B,hB,h⟩ := scalar_composition_bound n m (φ:=Real.log) (K:=Icc a M) (U:=Ioi 0)
    isCompact_Icc isOpen_Ioi (fun _ hx => ha.trans_le hx.1)
    (fun _ hx => Real.contDiffAt_log.mpr (ne_of_gt hx)) M
  exact ⟨B,hB,fun _ hs => h _ hs.toSphereBound (fun _ hx =>
    ⟨hs.lower_bound _ hx,(le_abs_self _).trans (hs.val hx)⟩)⟩

theorem exp_bound (n m : ℕ) (M : ℝ) :
    ∃ B, 0 < B ∧ ∀ s : Ambient n → ℝ, SphereBound m s M →
      Datum m (Real.exp ∘ s) (Real.exp (-M)) B := by
  obtain ⟨B,hB,h⟩ := scalar_composition_bound n m (φ:=Real.exp) (K:=Icc (-M) M)
    isCompact_Icc isOpen_univ (subset_univ _) (fun _ _ => Real.contDiff_exp.contDiffAt) M
  exact ⟨B,hB,fun _ hs => ⟨h _ hs (fun _ hx => abs_le.mp (hs.val hx)),fun _ hx =>
    Real.exp_le_exp.mpr (abs_le.mp (hs.val hx)).1⟩⟩

end PrescribedLp.Spherical
