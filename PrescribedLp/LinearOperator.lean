import PrescribedLp.SmoothJets
import PrescribedLp.EKMatrix
import PrescribedLp.Height

/-! # The linear elliptic problem on the sphere

The sign convention is `c u - a : D²u`. The derivatives are those of
the extension of degree zero.
-/

open Filter Metric Topology Set TauCeti Finset
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical

abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Coef (n : ℕ) (α : ℝ≥0) := Idx n → Idx n → H n α ℝ
abbrev Lin (n : ℕ) (α : ℝ≥0) := C2 n α →L[ℝ] H n α ℝ
abbrev axis {n : ℕ} (i : Idx n) : Ambient n := EuclideanSpace.single i 1

variable {α : ℝ≥0} {n : ℕ} {T : Lin n α} {a : Coef n α} {c : H n α ℝ}

def matrix (a : Coef n α) (p : RoundSphere n) : EK.Mat n :=
  Matrix.of (fun i j => a i j p)

def contract (A : EK.Mat n) (Q : Hess n) : ℝ :=
  ∑ i, ∑ j, A i j * Q (axis i) (axis j)

structure Represents (T : Lin n α) (a : Coef n α) (c : H n α ℝ) : Prop where
  equation : ∀ u p, T u p = c p * value u p - contract (matrix a p) (hessian u p)
  positive : ∀ p, 0 < c p
  monotone : ∀ p (Q : Hess n), (∀ v, Q v v ≤ 0) → contract (matrix a p) Q ≤ 0
  elliptic : ∃ l L, PDE.UniformlyEllipticOn univ (matrix a) l L

def Elliptic (T : Lin n α) : Prop := ∃ a c, Represents T a c

theorem hessian_at_max (u : C2 n α) (p : RoundSphere n)
    (h : ∀ q, value u q ≤ value u p) (v : Ambient n) :
    hessian u p v v ≤ 0 := by
  have hh (t) (ht : EK.line p v t ≠ 0) :
      lift u (EK.line p v t) ≤ lift u p := by
    rw [lift_point u ht,lift_coe]
    exact h _
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), EK.line (p:Ambient n) v t ≠ 0 :=
    (EK.line_deriv (p:Ambient n) v 0).continuousAt.eventually
      (by rw [EK.line_zero]; exact eventually_ne_nhds (point_ne p))
  have hm : IsLocalMax (lift u ∘ EK.line (p:Ambient n) v) 0 :=
    hn.mono fun t ht => by simpa only [Function.comp_apply,EK.line_zero] using hh t ht
  have hr := lift_reg u (point_ne p)
  have he := ChouWang.second_deriv_nonpos hm (EK.line_reg hr v).continuousAt
  rw [EK.line_second hr,EK.quad,second_coe] at he
  exact he

theorem Represents.le_zero (h : Represents T a c) {u : C2 n α} (hu : T u = 0)
    (p : RoundSphere n) : value u p ≤ 0 := by
  obtain ⟨q,_,hm⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty)
    (value u).continuous.continuousOn
  have he := h.equation u q
  rw [hu, HolderSpace.zero_apply] at he
  have hq := h.monotone q (hessian u q) (hessian_at_max u q fun _ => hm (mem_univ _))
  exact (hm (mem_univ p)).trans (nonpos_of_mul_nonpos_right
    (by linarith only [he,hq] : c q * value u q ≤ 0) (h.positive q))

theorem Elliptic.injective (h : Elliptic T) : Function.Injective T := by
  obtain ⟨a,c,h⟩ := h
  intro u v he
  apply value_inj
  exact HolderSpace.ext fun p => le_antisymm
    (sub_nonpos.mp (by simpa using h.le_zero (u:=u-v) (by rw [map_sub,he,sub_self]) p))
    (sub_nonpos.mp (by simpa using h.le_zero (u:=v-u) (by rw [map_sub,he,sub_self]) p))

theorem Represents.eq_at (h : Represents T a c) (u : C2 n α)
    {x : Ambient n} (hx : x ≠ 0) :
    (∑ i, ∑ j, radial 0 (a i j) x • fderiv ℝ (fderiv ℝ (lift u)) x
      (axis i) (axis j)) + fderiv ℝ (lift u) x 0 +
      (-radial 2 c x) * lift u x = -radial 2 (T u) x := by
  simp only [map_zero,add_zero,second u hx,radial_eq _ _ hx,pow_zero,one_mul,
    smul_apply,smul_eq_mul,lift_point u hx,h.equation u,
    contract,matrix,Matrix.of_apply]
  have he (r z b : ℝ) : r * (z*b) = z*(r*b) := mul_left_comm _ _ _
  conv_lhs =>
    arg 1
    arg 2
    ext i
    arg 2
    ext j
    rw [he]
  simp only [← mul_sum]
  ring

end PrescribedLp.Spherical
