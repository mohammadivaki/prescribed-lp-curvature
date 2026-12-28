import PrescribedLp.Elementary
import TauCeti.RingTheory.Polynomial.Vieta.Indexed

/-! # Superadditivity of consecutive elementary symmetric quotients

In the application on page 3 the speed is the elementary symmetric mean of
the radii. We first prove the inequality for consecutive quotients by
deleting one variable at a time.
-/

open Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {a b : Fin n → ℝ} {s : Finset (Fin n)}
set_option maxHeartbeats 650000

namespace SymmetricMean

def e (s : Finset (Fin n)) (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  (s.val.map a).esymm k

def ratio (s : Finset (Fin n)) (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  e s (k+1) a / e s k a

theorem e_univ (k : ℕ) (a : Fin n → ℝ) : e univ k a = elem k a :=
  esymm_map_val a univ k

theorem e_pos (hk : k ≤ s.card) (ha : ∀ i, 0 < a i) : 0 < e s k a := by
  rw [e, esymm_map_val]
  exact sum_pos (fun I _ => prod_pos fun i _ => ha i) (powersetCard_nonempty.mpr hk)

theorem e_erase (k : ℕ) (a : Fin n → ℝ) {i : Fin n} (hi : i ∈ s) :
    e s (k+1) a = e (s.erase i) (k+1) a + a i * e (s.erase i) k a := by
  unfold e
  rw [erase_val]
  conv_lhs => rw [← Multiset.cons_erase (show i ∈ s.val from hi), Multiset.map_cons]
  exact Multiset.esymm_cons _ _ _

theorem ratio_sum (s : Finset (Fin n)) (k : ℕ) (a : Fin n → ℝ) :
    (k+1 : ℝ) * ratio s k a = ∑ i ∈ s, a i * e (s.erase i) k a / e s k a := by
  rw [ratio, ← mul_div_assoc, ← sum_div]
  congr 1
  exact (Multiset.sum_map_mul_esymm_map_erase s.val a k).symm

theorem ratio_zero (s : Finset (Fin n)) (a : Fin n → ℝ) :
    ratio s 0 a = ∑ i ∈ s, a i := by
  simpa [e] using ratio_sum s 0 a

def harmonic (u v : ℝ) := u * v / (u + v)

theorem harmonic_mono {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (h : v ≤ w) :
    harmonic u v ≤ harmonic u w := by
  have hw := hv.trans_le h
  unfold harmonic
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hu.le]

theorem harmonic_add {u v w z : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z) :
    harmonic u v + harmonic w z ≤ harmonic (u+w) (v+z) := by
  unfold harmonic
  field_simp
  nlinarith [sq_nonneg (u*z - w*v)]

theorem ratio_succ (hk : k+2 ≤ s.card) (ha : ∀ i, 0 < a i) :
    ((↑(k+1:ℕ) : ℝ)+1) * ratio s (k+1) a =
      ∑ i ∈ s, harmonic (a i) (ratio (s.erase i) k a) := by
  rw [ratio_sum]
  refine sum_congr rfl fun i hi => ?_
  have hcard : k+1 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have h₁ := e_pos hcard ha
  have h₀ := e_pos (Nat.le_of_succ_le hcard) ha
  have h := ha i
  rw [e_erase _ _ hi, harmonic, ratio]
  field_simp
  ring

theorem ratio_pos (hk : k+1 ≤ s.card) (ha : ∀ i, 0 < a i) : 0 < ratio s k a :=
  div_pos (e_pos hk ha) (e_pos (Nat.le_of_succ_le hk) ha)

theorem ratio_add (hk : k+1 ≤ s.card) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ratio s k a + ratio s k b ≤ ratio s k (a+b) := by
  induction k generalizing s with
  | zero => simp [ratio_zero,sum_add_distrib]
  | succ k ih =>
    have hc (i) : 0 < (a+b) i := add_pos (ha i) (hb i)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(k+1:ℕ)+1 by positivity)
    rw [mul_add,ratio_succ hk ha,ratio_succ hk hb,ratio_succ hk hc,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hcard : k+1 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    have hu := ratio_pos hcard ha
    have hv := ratio_pos hcard hb
    exact (harmonic_add (ha i) hu (hb i) hv).trans
      (harmonic_mono (hc i) (add_pos hu hv) (ih hcard))

theorem prod_ratio (hk : k ≤ s.card) (ha : ∀ i, 0 < a i) :
    ∏ j ∈ range k, ratio s j a = e s k a := by
  induction k with
  | zero => simp [e]
  | succ k ih =>
    have h := Nat.le_of_succ_le hk
    rw [prod_range_succ, ih h, ratio, mul_div_cancel₀ _ (e_pos h ha).ne']

end SymmetricMean

end PrescribedLp
