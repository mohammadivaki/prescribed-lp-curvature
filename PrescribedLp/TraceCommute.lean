import PrescribedLp.GradientGeometry
import PrescribedLp.Trace

/-!
# Commuting the covariant derivatives in Proposition 2.3

We differentiate the homogeneous extension in Euclidean space and restrict to
great circles. The radial derivative of its Hessian accounts for the two
algebraic terms in the commutation formula.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PrescribedLp.Trace

open ChouWang PrescribedLp.Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : E → ℝ} {x : E}

/-- Directional derivative in the ambient space. -/
def dir (u : E) (s : E → ℝ) (x : E) := fderiv ℝ s x u

theorem dir_reg {a b : ℕ∞ω} (hs : ContDiffAt ℝ b s x) (hab : a+1 ≤ b) (u : E) :
    ContDiffAt ℝ a (dir u s) x :=
  (hs.fderiv_right hab).clm_apply contDiffAt_const

theorem dir_congr {f g : E → ℝ} (he : f =ᶠ[𝓝 x] g) (u : E) :
    dir u f x = dir u g x := by rw [dir, dir, he.fderiv_eq]

theorem dir_pair (hs : ContDiffAt ℝ 2 s x) (u v : E) :
    dir u (dir v s) x = fderiv ℝ (fderiv ℝ s) x u v := by
  unfold dir
  rw [fderiv_clm_apply ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero) (differentiableAt_const v)]
  simp

theorem dir_comm (hs : ContDiffAt ℝ 2 s x) (u v : E) :
    dir u (dir v s) x = dir v (dir u s) x := by
  rw [dir_pair hs, dir_pair hs, (hs.isSymmSndFDerivAt (by simp)).eq u v]

theorem dir_four (hs : ContDiffAt ℝ 4 s x) (u v : E) :
    dir u (dir u (dir v (dir v s))) x = dir v (dir v (dir u (dir u s))) x := by
  have hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 4 s y := hs.eventually (by simp)
  have he : dir u (dir v s) =ᶠ[𝓝 x] dir v (dir u s) :=
    hh.mono fun _ hy => dir_comm (hy.of_le (by norm_num)) u v
  have h1 : dir u (dir v (dir v s)) =ᶠ[𝓝 x] dir v (dir u (dir v s)) :=
    hh.mono fun _ hy => dir_comm (dir_reg hy (by norm_num) _) u v
  have h2 : dir v (dir u (dir u s)) =ᶠ[𝓝 x] dir u (dir v (dir u s)) :=
    hh.mono fun _ hy => dir_comm (dir_reg hy (by norm_num) _) v u
  have h3 : ContDiffAt ℝ 2 (dir v (dir u s)) x :=
    dir_reg (dir_reg hs (a := 3) (by norm_num) _) (by norm_num) _
  have he' : dir v (dir u (dir v s)) =ᶠ[𝓝 x] dir v (dir v (dir u s)) :=
    he.eventuallyEq_nhds.mono fun _ hy => dir_congr hy v
  rw [dir_congr h1, dir_congr h2, dir_congr he', dir_comm h3 u v]

theorem arc_second (hs : ContDiffAt ℝ 2 s x) (u : E) :
    deriv (deriv (s ∘ arc x u)) 0 = dir u (dir u s) x - dir x s x := by
  let f' (t : ℝ) := fderiv ℝ s (arc x u t) (velocity x u t)
  have he : deriv (s ∘ arc x u) =ᶠ[𝓝 0] f' := by
    have hh : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 s (arc x u t) := by
      apply (arc_deriv x u 0).continuousAt.eventually
      simpa using hs.eventually (by simp)
    filter_upwards [hh] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (arc_deriv x u t)).deriv
  have hD := along_arc ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) u
  have hd := (hD.clm_apply (velocity_deriv x u)).deriv
  rw [he.deriv_eq, dir_pair hs]
  simpa only [f', Function.comp_apply, velocity_zero, arc_zero, map_neg, sub_eq_add_neg, dir]
    using hd

variable [FiniteDimensional ℝ E]

theorem dir_pair_radii (hs : ContDiffAt ℝ 3 s x) (u v : E) :
    dir u (dir v s) x = ⟪radii s x u, v⟫ := by
  rw [dir_pair (hs.of_le (by norm_num)), hessian_pair hs]

theorem dir_radial (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) (v : E) :
    dir x (dir v (dir v s)) x = -dir v (dir v s) x := by
  have he : dir v (dir v s) =ᶠ[𝓝 x] fun y => ⟪radii s y v,v⟫ :=
    (hs.eventually (by simp)).mono fun _ hy => dir_pair_radii hy _ _
  rw [dir_congr he, dir_pair_radii hs, dir,
    fderiv_inner_apply ℝ ((dradii_reg hs).clm_apply (differentiableAt_const v))
      (differentiableAt_const v), fderiv_clm_apply (dradii_reg hs) (differentiableAt_const v)]
  simp [← third_symm hs v v x, third_radial ho hs]

theorem commute (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 4 s x) (u v : E) :
    deriv (deriv (dir v (dir v s) ∘ arc x u)) 0 -
    deriv (deriv (dir u (dir u s) ∘ arc x v)) 0 =
      dir v (dir v s) x - dir u (dir u s) x := by
  have hh (w : E) : ContDiffAt ℝ 2 (dir w (dir w s)) x :=
    dir_reg (dir_reg hs (a := 3) (by norm_num) _) (by norm_num) _
  have ht := hs.of_le (m := 3) (by norm_num)
  rw [arc_second (hh v), arc_second (hh u), dir_four hs, dir_radial ho ht, dir_radial ho ht]
  ring

end PrescribedLp.Trace
