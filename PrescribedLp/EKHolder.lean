import PrescribedLp.EKEquation

/-! # A common Hölder exponent for the two equations -/

open Metric Filter Topology Set
noncomputable section
namespace PrescribedLp.EK
open PrescribedLp.Gradient Isotropic

variable {n k : ℕ} {m M A : ℝ} {x y : Ambient n}
    {s v f : Ambient n → ℝ} {φ : Args → ℝ}

def shell (n : ℕ) := {y : Ambient n | 1/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2}
def inside (n : ℕ) := {y : Ambient n | 1/2 < ‖y‖ ∧ ‖y‖ < 2}

theorem shell_compact (n : ℕ) : IsCompact (shell n) := by
  have he : shell n = {x : Ambient n | 1/2 ≤ ‖x‖} ∩ closedBall 0 2 := by
    ext x; simp [shell]
  rw [he]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem inside_open (n : ℕ) : IsOpen (inside n) :=
  (show IsOpen (Ioo (1/2:ℝ) 2) from isOpen_Ioo).preimage
    (continuous_norm : Continuous (fun x : Ambient n => ‖x‖))

theorem mem_inside (hx : ‖x‖ = 1) : x ∈ inside n := by
  unfold inside
  simp [hx]; norm_num

theorem inside_sub (n : ℕ) : inside n ⊆ shell n := fun _ h => ⟨h.1.le,h.2.le⟩

theorem ball_sub_band (hx : x ∈ shell n) : ball x (1/4) ⊆ band n := by
  intro y hy
  have h := (abs_le.mp (abs_norm_sub_norm_le y x))
  rw [← dist_eq_norm] at h
  rw [mem_ball] at hy
  exact ⟨by linarith only [h.1,hy,hx.1],by linarith only [h.2,hy,hx.2]⟩

theorem shell_sub (n : ℕ) : shell n ⊆ band n :=
  fun _ hx => ball_sub_band hx (mem_ball_self (by norm_num))

/-- A fixed annulus suffices. No choice of a principal frame enters the
constants in the estimate. -/
theorem hessian_holder (hk0 : 0 < k) (hk : k ≤ n)
    (hφ : SmoothLaw φ) (hm : 0 < m) (hM : 0 < M) (hA : 0 < A) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C ∧
      ∀ {s v f : Ambient n → ℝ}, Equation k φ s v f m M A →
      ∀ x ∈ shell n, ∀ y ∈ shell n,
      ‖fderiv ℝ (fderiv ℝ (extend s)) y - fderiv ℝ (fderiv ℝ (extend s)) x‖ ≤
        C * dist y x ^ γ := by
  obtain ⟨l,L,B,hl,hlL,hB,ht⟩ := uniform_touch hk0 hk hφ hm hM hA
  obtain ⟨γ,C,hγ,hγ',hC,h⟩ := uniform_interior n hl hlL
  let R : ℝ := 1/8
  let D := 8*M + B*R + B*R^2
  have hR : 0 < R := by norm_num [R]
  have hD : 0 < D := by unfold D; positivity
  let P := max (C*D) (16*M)
  have hP : 0 < P := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨γ,P / R^γ,hγ,hγ',by positivity,?_⟩
  intro s v f hs x hx y hy
  let u := extend s
  by_cases hxy : dist y x < R
  · have hb := ball_sub_band hx
    have hu : ContDiffOn ℝ 4 u (ball x (1/4)) := fun z hz =>
      (hs.smooth.extend_at (band_ne (hb hz))).contDiffWithinAt
    have hr : closedBall x R ⊆ ball x (1/4) := closedBall_subset_ball (by norm_num [R])
    have he := h isOpen_ball (convex_ball x (1/4)) hB (by positivity : 0 ≤ 8*M)
      hu (ht hs hb) (fun z hz => hs.sol.quad_band (hb hz)) hR hr (mem_ball.mpr hxy)
    apply he.trans
    change C * (dist y x / R)^γ * D ≤ _
    rw [Real.div_rpow dist_nonneg hR.le]
    calc
      _ = (C*D / R^γ) * dist y x ^ γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  have hi := Real.rpow_le_rpow hR.le (le_of_not_gt hxy) hγ.le
  have he := (norm_sub_le _ _).trans (add_le_add (hs.sol.jet (shell_sub n hy)).second
    (hs.sol.jet (shell_sub n hx)).second)
  apply he.trans
  calc
    8*M + 8*M ≤ P := le_trans (le_of_eq (by ring : 8*M+8*M = 16*M)) (le_max_right _ _)
    _ = P / R^γ * R^γ := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

end PrescribedLp.EK
