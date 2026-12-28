import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Supporting hyperplanes on the positive cone

The estimate in Remark 2.4 uses no differentiability of the concave
one-homogeneous function of the principal radii.
-/
open Set Filter Topology Finset
noncomputable section
namespace PrescribedLp

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b w : Fin n → ℝ}
set_option maxHeartbeats 650000

def positiveCone (n : ℕ) := {r : Fin n → ℝ | ∀ i, 0 < r i}

theorem cone_open (n : ℕ) : IsOpen (positiveCone n) := by
  rw [show positiveCone n = ⋂ i, {r : Fin n → ℝ | 0 < r i} by ext; simp [positiveCone]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem cone_convex (n : ℕ) : Convex ℝ (positiveCone n) := by
  intro r hr s hs a b ha hb hab i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with rfl|ha'
  · simp only [zero_add] at hab
    simpa [hab] using hs i
  exact add_pos_of_pos_of_nonneg (mul_pos ha' (hr i)) (mul_nonneg hb (hs i).le)

structure ConcaveSpeed (F : (Fin n → ℝ) → ℝ) : Prop where
  positive : ∀ a ∈ positiveCone n, 0 < F a
  normalized : F (fun _ => 1) = 1
  symmetric : ∀ a ∈ positiveCone n, ∀ σ : Equiv.Perm (Fin n), F (a ∘ σ) = F a
  homogeneous : ∀ a ∈ positiveCone n, ∀ t : ℝ, 0 < t → F (t • a) = t * F a
  concave : ConcaveOn ℝ (positiveCone n) F

theorem ConcaveSpeed.open_hypograph (h : ConcaveSpeed F) :
    IsOpen {p : (Fin n → ℝ) × ℝ | p.1 ∈ positiveCone n ∧ p.2 < F p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc := (h.concave.continuousOn (cone_open _)).continuousAt ((cone_open _).mem_nhds hp.1)
  have he : ∀ᶠ z : (Fin n → ℝ) × ℝ in 𝓝 p, z.2 < F z.1 :=
    continuousAt_snd.tendsto.eventually_lt (hc.tendsto.comp continuousAt_fst) hp.2
  exact inter_mem (continuousAt_fst.preimage_mem_nhds ((cone_open _).mem_nhds hp.1)) he

theorem ConcaveSpeed.support_functional (h : ConcaveSpeed F) (ha : a ∈ positiveCone n) :
    ∃ L : (Fin n → ℝ) × ℝ →L[ℝ] ℝ, 0 < L (0,1) ∧ L (a,F a) = 0 ∧
      ∀ b ∈ positiveCone n, L (b,F b) ≤ 0 := by
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point (x:=(a,F a))
    h.concave.convex_strict_hypograph h.open_hypograph (by simp)
  have h₀ : 0 < L (0,1) := by
    have hh := hL ((a,F a) - (0,1)) ⟨by simpa using ha,by simp⟩
    rw [map_sub] at hh
    linarith only [hh]
  have hle (b) (hb : b ∈ positiveCone n) : L (b,F b) ≤ L (a,F a) := by
    by_contra! hlt
    let d := (L (b,F b) - L (a,F a)) / L (0,1)
    have hd : 0 < d := div_pos (sub_pos.mpr hlt) h₀
    have he := hL ((b,F b) - d • (0,1)) ⟨by simpa using hb,by simpa using hd⟩
    rw [map_sub,map_smul,smul_eq_mul,show d * L (0,1) = L (b,F b) - L (a,F a) from
      div_mul_cancel₀ _ h₀.ne'] at he
    linarith only [he]
  have hs (t : ℝ) (ht : 0 < t) : t * L (a,F a) ≤ L (a,F a) := by
    have hh := hle (t • a) (fun i => mul_pos ht (ha i))
    rw [h.homogeneous _ ha _ ht] at hh
    rw [← smul_eq_mul,← map_smul]
    exact hh
  have he : L (a,F a) = 0 := by linarith only [hs 2 (by norm_num),hs (1/2) (by norm_num)]
  exact ⟨L,h₀,he,fun b hb => (hle b hb).trans_eq he⟩

structure UpperPlane (F : (Fin n → ℝ) → ℝ) (a w : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  touch : ∑ i, w i * a i = F a
  majorize : ∀ b ∈ positiveCone n, F b ≤ ∑ i, w i * b i

theorem ConcaveSpeed.upper_plane (h : ConcaveSpeed F) (ha : a ∈ positiveCone n) :
    ∃ w, UpperPlane F a w := by
  obtain ⟨L,h₀,he,hb⟩ := h.support_functional ha
  let w (i : Fin n) := -L (Pi.single i 1,0) / L (0,1)
  have hw (b : Fin n → ℝ) : ∑ i, w i * b i = -L (b,0) / L (0,1) := by
    have hsum : ∑ i, b i • ((Pi.single i 1,0) : (Fin n → ℝ) × ℝ) = (b,0) := by
      apply Prod.ext
      · ext j
        simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [eq_div_iff h₀.ne',sum_mul,← hsum,map_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_right_comm]
    unfold w
    rw [div_mul_cancel₀ _ h₀.ne',neg_mul,mul_comm]
  have hs (b : Fin n → ℝ) : L (b,F b) = L (b,0) + F b * L (0,1) := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp
  have heq : ∑ i, w i * a i = F a := by
    rw [hw,div_eq_iff h₀.ne']
    linarith only [he,hs a]
  have hmaj (b) (hb' : b ∈ positiveCone n) : F b ≤ ∑ i, w i * b i := by
    rw [hw,le_div_iff₀ h₀]
    linarith only [hb b hb',hs b]
  refine ⟨w,?_,heq,hmaj⟩
  intro i
  by_contra! hi
  let t := F a / (-w i)
  have ht := div_pos (h.positive _ ha) (neg_pos.mpr hi)
  have hg : a + Pi.single i t ∈ positiveCone n := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using add_pos (ha i) ht
    · simpa [Pi.single_apply,hj] using ha j
  have hh := (h.positive _ hg).trans_le (hmaj _ hg)
  simp only [Pi.add_apply,mul_add,sum_add_distrib,heq,Pi.single_apply,mul_ite,mul_zero,
    sum_ite_eq',Finset.mem_univ,ite_true] at hh
  have hmul : t * (-w i) = F a := div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
  linarith only [hh,hmul]

end PrescribedLp
