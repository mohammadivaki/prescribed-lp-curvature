import PrescribedLp.EKWeights
import PrescribedLp.AuxiliaryTrace
import PrescribedLp.GradientEstimate

/-! # The supporting inequality in an ambient frame -/

noncomputable section
namespace PrescribedLp.EK

open Trace PrescribedLp.Gradient Finset
open scoped RealInnerProductSpace

variable {n k : ℕ} {a b : Fin n → ℝ} {M z : ℝ} {x y : Ambient n}
  {s v : Ambient n → ℝ}

/-- The principal frame with the normal as its first vector. -/
def frame (x : Ambient n) (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    Fin (n+1) → Ambient n := Fin.cons x (fun i => (e i : Ambient n))

theorem frame_orthonormal (hx : ‖x‖ = 1) (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    Orthonormal ℝ (frame x e) := by
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp [frame,hx]
  · simp [frame,Ne.symm (Fin.succ_ne_zero b),mem_tang.mp (e b).prop]
  · simp [frame,real_inner_comm x (e a : Ambient n),mem_tang.mp (e a).prop]
  · simp only [frame,Fin.cons_succ,Fin.succ_inj]
    exact orthonormal_iff_ite.mp e.orthonormal a b

theorem parseval_full {e : Fin (n+1) → Ambient n} (he : Orthonormal ℝ e) (w : Ambient n) :
    ∑ i, ⟪e i,w⟫ ^ 2 = ‖w‖ ^ 2 := by
  have hh := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Ambient])
  simpa only [OrthonormalBasis.coe_mk] using parseval (OrthonormalBasis.mk he hh.ge) w

theorem tangent_sum (hx : ‖x‖ = 1) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (w : Ambient n) :
    ∑ i, ⟪(e i : Ambient n),w⟫ ^ 2 = ‖w‖ ^ 2 - ⟪x,w⟫ ^ 2 := by
  have h := parseval_full (frame_orthonormal hx e) w
  rw [Fin.sum_univ_succ] at h
  simp only [frame,Fin.cons_zero,Fin.cons_succ] at h
  exact eq_sub_of_add_eq' h

/-- Spectral resolution of the Hessian of the one-homogeneous extension. -/
structure DiagonalAt (s : Ambient n → ℝ) (x : Ambient n) (a : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) : Prop where
  normal : ‖x‖ = 1
  eq : ∀ w : Ambient n, fderiv ℝ (fderiv ℝ s) x w w =
    ∑ i, ⟪(e i : Ambient n),w⟫ ^ 2 * a i

theorem has_diagonal (hx : ‖x‖ = 1) (hr : HasRadii x (radiiForm s v x) a)
    (hs : ContDiffAt ℝ 3 s x) :
    ∃ e, DiagonalAt (extend s) x (fun i => a i + (s x - v x)) e := by
  have hr' : HasRadii x (radiiForm (extend s) (extend s) x)
      (fun i => a i + (s x - v x)) := by
    refine (hr.translate s).congr ?_
    intro u hu ho
    rw [radiiForm,radiiForm,extend_arc s hx hu ho,extend_eq _ hx]
  have h := extend_regular hx hs
  obtain ⟨e,he⟩ := principal_frame hx (extend_homogeneous _) h hr'
  refine ⟨e,hx,fun w => ?_⟩
  have hd := diagonal (extend_homogeneous _) h he w
  rwa [Gradient.radiiForm_eq (extend_homogeneous _) h, hessian_pair h] at hd

variable {e : OrthonormalBasis (Fin n) ℝ (tang x)}
  {g : OrthonormalBasis (Fin n) ℝ (tang y)}

def quad (s : Ambient n → ℝ) (x w : Ambient n) := fderiv ℝ (fderiv ℝ s) x w w

theorem DiagonalAt.principal (h : DiagonalAt s x a e) (i : Fin n) :
    quad s x (e i) = a i := by
  rw [quad,h.eq, sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,Submodule.norm_coe,e.norm_eq_one,one_pow,one_pow,one_mul]
  · intro j _ hne
    have hji : ⟪(e j : Ambient n),(e i : Ambient n)⟫ = 0 := e.orthonormal.inner_eq_zero hne
    rw [hji, zero_pow (by decide : 2 ≠ 0), zero_mul]
  · simp

theorem DiagonalAt.bound (h : DiagonalAt s x a e)
    (ha : ∀ i, |a i| ≤ M) (w : Ambient n) :
    |quad s x w| ≤ M * (‖w‖ ^ 2 - ⟪x,w⟫ ^ 2) := by
  rw [quad,h.eq,← tangent_sum h.normal e w, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm M]
  exact mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)

theorem DiagonalAt.radial (h : DiagonalAt s x a e) : quad s x x = 0 := by
  rw [quad,h.eq]
  exact sum_eq_zero fun i _ => by
    rw [real_inner_comm,mem_tang.mp (e i).prop,zero_pow (by decide : 2 ≠ 0),zero_mul]

theorem DiagonalAt.near_normal (h : DiagonalAt s y b g)
    (hM : 0 ≤ M) (hb : ∀ j, |b j| ≤ M) (x : Ambient n) :
    |quad s y x| ≤ M * dist x y ^ 2 := by
  have he : quad s y x = quad s y (x-y) := by
    rw [quad,quad,h.eq,h.eq]
    exact sum_congr rfl fun j _ => by
      rw [inner_sub_right,real_inner_comm y (g j : Ambient n),mem_tang.mp (g j).prop,sub_zero]
  rw [he,dist_eq_norm]
  exact (h.bound hb _).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hM)

def wt (k : ℕ) (a : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons 1 (speedWeight k a)

def test (w : Fin (n+1) → ℝ) (d : Fin (n+1) → Ambient n)
    (s : Ambient n → ℝ) (y : Ambient n) := ∑ i, w i * quad s y (d i)

theorem test_split (k : ℕ) (a : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (s : Ambient n → ℝ) (y : Ambient n) :
    test (wt k a) (frame x e) s y = quad s y x + ∑ i, speedWeight k a i * quad s y (e i) := by
  simp only [test,Fin.sum_univ_succ,frame,wt,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem test_eq (hk0 : 0 < k) (hk : k ≤ n)
    (h : DiagonalAt s x (fun i => a i + z) e) (ha : ∀ i, 0 < a i) :
    test (wt k a) (frame x e) s x = speed k a + (∑ i, speedWeight k a i)*z := by
  rw [test_split,h.radial,zero_add]
  simp only [h.principal,mul_add,sum_add_distrib,← sum_mul,speed_euler hk0 hk ha]

/-- At x the comparison is exact. At the nearby normal y the loss due to
the difference of the tangent spaces is quadratic in the distance. -/
theorem test_lower (hk0 : 0 < k) (hk : k ≤ n) (ha : ∀ i, 0 < a i)
    (hx : ‖x‖ = 1) (e : OrthonormalBasis (Fin n) ℝ (tang x))
    (h : DiagonalAt s y (fun i => b i + z) g) (hb : ∀ j, 0 < b j)
    (hM : 0 ≤ M) (hu : ∀ j, |b j + z| ≤ M) :
    speed k b + (∑ i, speedWeight k a i)*z -
      (1 + ∑ i, speedWeight k a i) * M * dist x y ^ 2 ≤
        test (wt k a) (frame x e) s y := by
  let P := Matrix.of (fun i j => ⟪(g j : Ambient n),(e i : Ambient n)⟫ ^ 2)
  have he (i) : ‖(e i : Ambient n)‖ = 1 := e.norm_eq_one i
  have hg (j) : ‖(g j : Ambient n)‖ = 1 := g.norm_eq_one j
  have hr (i : Fin n) : ∑ j, P i j = 1 - ⟪y,(e i : Ambient n)⟫ ^ 2 := by
    simpa only [P, Matrix.of_apply, he,one_pow] using tangent_sum h.normal g (e i)
  have hc (j : Fin n) : ∑ i, P i j ≤ 1 := by
    have h' := tangent_sum hx e (g j)
    rw [hg,one_pow] at h'
    refine le_trans (le_of_eq ?_) (h'.le.trans (sub_le_self _ (sq_nonneg _)))
    exact sum_congr rfl fun i _ => congrArg (fun t : ℝ => t^2)
      (real_inner_comm (e i : Ambient n) (g j : Ambient n))
  have herr (i : Fin n) : 1 - ∑ j, P i j ≤ dist x y ^ 2 := by
    rw [hr, sub_sub_cancel,dist_comm,dist_eq_norm]
    have hi := abs_real_inner_le_norm (y-x) (e i : Ambient n)
    rw [inner_sub_left,mem_tang.mp (e i).prop,sub_zero,he,mul_one] at hi
    exact sq_le_sq.mpr (hi.trans (le_abs_self _))
  have hl := plane_compare hk0 hk ha hb hM (fun j => (abs_le.mp (hu j)).2)
    P (fun i j => sq_nonneg _) (fun i => (hr i).le.trans (sub_le_self _ (sq_nonneg _))) hc herr
  have hh := (abs_le.mp (h.near_normal hM hu x)).1
  rw [test_split]
  simp only [quad, h.eq] at *
  apply le_trans _ (add_le_add hh hl)
  exact le_of_eq (by ring)

end PrescribedLp.EK
