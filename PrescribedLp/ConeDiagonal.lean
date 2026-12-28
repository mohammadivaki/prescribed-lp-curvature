import PrescribedLp.ConcaveSpeed
import PrescribedLp.Comparison
import PrescribedLp.Concavity

/-! # The supporting inequality in an arbitrary orthonormal frame -/
open Set Filter Topology Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b w : Fin n → ℝ}
set_option maxHeartbeats 650000

theorem ConcaveSpeed.constant (h : ConcaveSpeed F) {t : ℝ} (ht : 0 < t) :
    F (fun _ => t) = t := by
  simpa only [Pi.smul_def,smul_eq_mul,mul_one,h.normalized] using
    h.homogeneous (fun _ => 1) (fun _ => one_pos) t ht

theorem ConcaveSpeed.mono (h : ConcaveSpeed F)
    (ha : a ∈ positiveCone n) (hb : b ∈ positiveCone n) (hab : ∀ i, a i ≤ b i) :
    F a ≤ F b := by
  obtain ⟨w,hw⟩ := h.upper_plane hb
  rw [← hw.touch]
  exact (hw.majorize _ ha).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hw.nonneg i))

theorem speed_concave (hk0 : 0 < k) (hk : k ≤ n) : ConcaveSpeed (n:=n) (speed k) := by
  refine ⟨fun _ ha => speed_pos hk ha,speed_const hk hk0.ne' one_pos,
    fun a _ σ => by simp only [speed,curvature_perm],
    fun _ ha _ ht => speed_scale hk hk0.ne' ha ht,cone_convex n,?_⟩
  intro r hr s hs t u ht hu htu
  have hh := cone_convex n hr hs ht hu htu
  rw [← speed_euler hk0 hk hh]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (speed_support hk0 hk hh hr) ht).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · apply (mul_le_mul_of_nonneg_left (speed_support hk0 hk hh hs) hu).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

open Matrix

theorem UpperPlane.frame (h : UpperPlane F a w) (hc : ConcaveSpeed F)
    (hb : ∀ i, 0 < b i) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    F b ≤ ∑ i, w i * (M *ᵥ b) i := by
  obtain ⟨u, hu, hsum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.permMatrix_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ σ, u σ * F b := by rw [← sum_mul, hsum, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun σ _ => ?_
      have he := hc.symmetric b hb σ
      have h := h.majorize (b ∘ σ) (fun i => hb (σ i))
      rw [he] at h
      refine (mul_le_mul_of_nonneg_left h (hu σ)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem UpperPlane.diagonal (h : UpperPlane F a w) (hc : ConcaveSpeed F)
    (hb : ∀ i, 0 < b i)
    (P : Fin n → Fin n → ℝ) (row : ∀ i, ∑ j, P i j ^ 2 = 1)
    (col : ∀ j, ∑ i, P i j ^ 2 = 1)
    (d : Fin n → ℝ) (hd : ∀ i, d i = ∑ j, P i j ^ 2 * b j) :
    F b ≤ ∑ i, w i * d i := by
  let M := Matrix.of (fun i j => P i j ^ 2)
  have hM : M ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _, row, col⟩
  rw [show d = M *ᵥ b from funext hd]
  exact h.frame hc hb hM

end PrescribedLp
