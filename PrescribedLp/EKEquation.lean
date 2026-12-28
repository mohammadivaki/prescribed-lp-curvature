import PrescribedLp.EKTouch
import PrescribedLp.EKSupport

/-! # The Evans–Krylov estimate for the curvature quotient

The unknown is extended with degree one. In the direction normal to
the sphere we use the coefficient one. This restores ellipticity in the
ambient space. The change in the radial direction contributes an error
of order two to the supporting inequality.
-/

open Filter Topology Metric Set Finset
open scoped RealInnerProductSpace
noncomputable section

namespace PrescribedLp.EK
open PrescribedLp.Gradient Isotropic

variable {n k : ℕ} {m M A l L B : ℝ} {x y : Ambient n}
    {s v f : Ambient n → ℝ} {φ : Args → ℝ}

structure Equation (k : ℕ) (φ : Args → ℝ) (s v f : Ambient n → ℝ)
    (m M A : ℝ) : Prop where
  smooth : Smooth 4 s
  sol : Field s m M
  shift : Field v m M
  datum : Field f m M
  radii : ∀ x, ‖x‖ = 1 → ∃ r : Fin n → ℝ, HasRadii x (radiiForm s v x) r ∧
    (∀ i, 1/A ≤ r i ∧ r i ≤ A) ∧ speed k r = φ (s x,v x,f x)

theorem Equation.diagonal (h : Equation k φ s v f m M A) (hA : 0 < A) (hx : ‖x‖ = 1) :
    ∃ (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (tang x)),
      DiagonalAt (extend s) x (fun i => r i + (s x-v x)) e ∧
      (∀ i, 0 < r i) ∧ (∀ i, 1/A ≤ r i ∧ r i ≤ A) ∧
      (∀ i, |r i + (s x-v x)| ≤ A+2*M) ∧ speed k r = φ (s x,v x,f x) := by
  obtain ⟨r,hr,hb,he⟩ := h.radii _ hx
  obtain ⟨e,hd⟩ := has_diagonal hx hr ((h.smooth _ hx).of_le (by norm_num))
  have hp (i) := (one_div_pos.mpr hA).trans_le (hb i).1
  refine ⟨r,e,hd,hp,hb,fun i => ?_,he⟩
  apply (abs_add_le _ _).trans
  rw [abs_of_pos (hp i),two_mul]
  exact add_le_add (hb i).2 ((abs_sub _ _).trans (add_le_add (h.sol.val _ hx) (h.shift.val _ hx)))

theorem Equation.touch (h : Equation k φ s v f m M A)
    (hk0 : 0 < k) (hk : k ≤ n) (hA : 0 < A) (hM : 0 < M)
    (hl : 0 < l) (hl1 : l ≤ 1) (hL : 1 ≤ L)
    (hw : ∀ r : Fin n → ℝ, (∀ i, 1/A ≤ r i ∧ r i ≤ A) →
      ∀ i, speedWeight k r i ∈ Icc l L)
    (hb : ∀ {X : Ambient n} {W : ℝ}, ‖X‖ = 1 → W ∈ Icc 0 (n*L) →
      ∀ y ∈ band n, JetBound (support φ (A+2*M) s v f X W) y B)
    {Ω : Set (Ambient n)} (hΩ : Ω ⊆ band n) (hx : x ∈ Ω) :
    Touch (extend s) Ω x l L B := by
  have hn := band_ne (hΩ hx)
  have hi := normal_norm hn
  obtain ⟨r,e,he,hp,hr,_,hF⟩ := h.diagonal hA hi
  let W := ∑ i, speedWeight k r i
  have hW : W ∈ Icc 0 (n*L) := by
    refine ⟨sum_nonneg fun i _ => hl.le.trans (hw r hr i).1,?_⟩
    simpa using sum_le_sum (s:=univ) (fun i _ => (hw r hr i).2)
  have hh := hb hi hW
  have hd := h.smooth.lower (l:=2) (by norm_num)
  refine ⟨wt k r,frame (normal x) e,support φ (A+2*M) s v f (normal x) W,
    frame_orthonormal hi e,?_,?_,?_,fun y hy => ⟨(hh y (hΩ hy)).smooth,(hh y (hΩ hy)).first⟩,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [wt,Fin.cons_zero] using And.intro hl1 hL
    · simpa only [wt,Fin.cons_succ] using And.intro (hw r hr j).1 (hw r hr j).2
  · rw [support_eq _ _ _ _ _ _ _ hn,hd.test_normal hn,test_eq hk0 hk he hp,hF,
      dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  · intro y hy
    have hn' := band_ne (hΩ hy)
    obtain ⟨b,g,hg,hbp,_,hu,hG⟩ := h.diagonal hA (normal_norm hn')
    rw [support_eq _ _ _ _ _ _ _ hn',hd.test_normal hn',← hG]
    exact mul_le_mul_of_nonneg_left (test_lower hk0 hk hp hi e hg hbp (by positivity) hu)
      (by positivity)
  · intro z hz
    have hzz := (hh x (hΩ hx)).second_unit hz hz
    rw [Real.norm_eq_abs] at hzz
    exact (abs_le.mp hzz).1

theorem uniform_touch (hk0 : 0 < k) (hk : k ≤ n)
    (hφ : SmoothLaw φ) (hm : 0 < m) (hM : 0 < M) (hA : 0 < A) :
    ∃ l L B, 0 < l ∧ l ≤ L ∧ 0 ≤ B ∧
      ∀ {s v f : Ambient n → ℝ}, Equation k φ s v f m M A →
      ∀ {Ω : Set (Ambient n)}, Ω ⊆ band n → ∀ x ∈ Ω, Touch (extend s) Ω x l L B := by
  obtain ⟨l,L,hl,hl1,hL,hw⟩ := weight_bounds hk0 hk (le_max_left 1 A)
  obtain ⟨B,hB,hb⟩ := support_bound n hφ hm M (A+2*M) (n*L)
  refine ⟨l,L,B,hl,hl1.trans hL,hB,?_⟩
  intro s v f h Ω hΩ x hx
  have hw' (r : Fin n → ℝ) (hr : ∀ i, 1/A ≤ r i ∧ r i ≤ A) :=
    hw r fun i => ⟨(one_div_le_one_div_of_le hA (le_max_right _ _)).trans (hr i).1,
      (hr i).2.trans (le_max_right _ _)⟩
  exact h.touch hk0 hk hA hM hl hl1 hL hw' (hb h.sol h.shift h.datum) hΩ hx

end PrescribedLp.EK
