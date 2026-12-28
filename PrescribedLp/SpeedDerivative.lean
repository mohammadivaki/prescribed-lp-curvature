import PrescribedLp.Principal

/-! # The differential of the rooted curvature quotient

The first variation of a sum of principal minors at a diagonal matrix
depends only on the diagonal of the variation. No regularity of the
principal frame is needed.
-/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

variable {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}

theorem root_derivative {a : ℝ → ℝ} {w : Fin n → ℝ}
    (hk : k ≤ n) (hr : ∀ i, 0 < r i) (ha : a 0 = curvature k r)
    (h : HasDerivAt a (-curvature k r * ∑ i, logWeight k r i * w i) 0) :
    HasDerivAt (fun t => ((n.choose k:ℝ) / a t) ^ (k:ℝ)⁻¹)
      (∑ i, speedWeight k r i * w i) 0 := by
  have hc := curvature_pos hk hr
  have hp := choose_pos hk
  have hdiv := (hasDerivAt_const (0:ℝ) (n.choose k:ℝ)).div h (ha.trans_ne hc.ne')
  have he := hdiv.rpow_const (p := (k:ℝ)⁻¹)
    (Or.inl (by simp only [Pi.div_apply,ha]; exact (div_pos hp hc).ne'))
  apply he.congr_deriv
  simp only [Pi.div_apply,ha,Real.rpow_sub_one (div_pos hp hc).ne',speedWeight,
    mul_assoc,← mul_sum,speed]
  field_simp
  ring

def vary (z : Block n) (Q : Hess n) (b t : ℝ) : Block n :=
  (z.1,z.2.1 + t • Q,z.2.2 + t * b)

@[simp] theorem vary_zero (z : Block n) (Q : Hess n) (b : ℝ) : vary z Q b 0 = z := by
  simp [vary]

set_option maxHeartbeats 850000 in
theorem vary_deriv (z : Block n) (Q : Hess n) (b : ℝ) :
    HasDerivAt (vary z Q b) (0,Q,b) 0 := by
  have hd := hasDerivAt_id' (0:ℝ)
  unfold vary
  simpa only [one_smul,one_mul] using (hasDerivAt_const (0:ℝ) z.1).prodMk
    (((hd.smul_const Q).const_add z.2.1).prodMk ((hd.mul_const b).const_add z.2.2))

theorem Principal.varied_diag (h : Principal u p d r e) (Q : Hess n) (b t : ℝ) :
    (fun i => coords (EK.frame p.val e) (vary (block u p d) Q b t) i i) =
      Fin.cons (α:=fun _ => ℝ) 0 (fun i => r i + t * (Q (e i) (e i) + b)) := by
  funext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [coords,EK.frame,projected_pair,vary,block,proj_self (norm_sphere_point p)]
  · simp only [coords,Matrix.of_apply,EK.frame,Fin.cons_succ,projected_pair,vary,block,proj_tan]
    rw [real_inner_self_eq_norm_sq, show ‖(e a : Ambient n)‖ = 1 from e.orthonormal.norm_eq_one a,← h.eigen]
    simp
    ring


set_option maxHeartbeats 850000

theorem Principal.variation (h : Principal u p d r e) (hk : k ≤ n) (hr : ∀ i, 0 < r i)
    (Q : Hess n) (b : ℝ) :
    HasDerivAt (fun t => speedAt k (vary (block u p d) Q b t))
      (∑ i, speedWeight k r i * (Q (e i) (e i) + b)) 0 := by
  let V := vary (block u p d) Q b
  let A (t : ℝ) := coords (EK.frame p.val e) (V t)
  let a (t : ℝ) (i : Fin n) := r i + t * (Q (e i) (e i) + b)
  have ha : a 0 = r := by ext; simp [a]
  have hA : A 0 = Matrix.diagonal (Fin.cons (α:=fun _ => ℝ) 0 r) := by
    simp [A,V,h.diag]
  have hd (i j : Idx n) : DifferentiableAt ℝ (fun t => A t i j) 0 :=
    ((coords_smooth _ _ _).differentiable (by simp) _).comp 0
      (vary_deriv _ _ _).differentiableAt
  have paired (j : ℕ) (hj : j ≤ n) :
      ∃ D, HasDerivAt (fun t => Spherical.sigma j (V t)) D 0 ∧ HasDerivAt (fun t => elem j (a t)) D 0 := by
    obtain ⟨D,h₁,h₂⟩ := minorSum_deriv j hA hd
    refine ⟨D,h₁.congr_of_eventuallyEq (.of_forall fun t =>
      sigma_coords (EK.frame_orthonormal (norm_sphere_point p) e) j hj _),
      h₂.congr_of_eventuallyEq (.of_forall fun t => ?_)⟩
    unfold A V
    dsimp only
    rw [h.varied_diag,elem_cons_zero]
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < a t i := by
    refine eventually_all.mpr fun i =>
      (show ContinuousAt (fun t => a t i) (0:ℝ) from by unfold a; fun_prop).eventually
        (lt_mem_nhds ?_)
    simpa [ha] using hr i
  obtain ⟨D,h₁,h₂⟩ := paired (n-k) (Nat.sub_le n k)
  obtain ⟨D',h₃,h₄⟩ := paired n le_rfl
  have hσ (j : ℕ) (hj : j ≤ n) : Spherical.sigma j (V 0) = elem j r := by simp [V,h.sigma _ hj]
  have ne := (elem_pos (k:=n) le_rfl hr).ne'
  apply root_derivative (a:=fun t => Spherical.sigma (n-k) (V t) / Spherical.sigma n (V t)) hk hr
  · rw [hσ _ (Nat.sub_le n k),hσ _ le_rfl,curvature_quotient hk hr]
  have dd := h₂.fun_div h₄ (by rw [ha]; exact ne)
  have dd' := dd.congr_of_eventuallyEq (f₁:=fun t => curvature k (a t))
    (hp.mono fun _ h' => curvature_quotient hk h')
  have hc := curvature_deriv (a:=a) (w:=fun i => Q (e i) (e i) + b) k hk
    (by rw [ha]; exact hr) (fun i => by
      simpa only [a,one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (Q (e i) (e i) + b)).const_add (r i)))
  have he := dd'.unique hc
  rw [ha] at he
  apply (h₁.fun_div h₃ (by rw [hσ _ le_rfl]; exact ne)).congr_deriv
  rw [hσ _ (Nat.sub_le n k),hσ _ le_rfl]
  exact he

theorem Principal.smooth (h : Principal u p d r e) (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    ContDiffAt ℝ ∞ (speedAt k) (block u p d) :=
  speedAt_smooth hk (by rw [h.sigma _ (Nat.sub_le n k)]; exact elem_pos (Nat.sub_le n k) hr)
    (by rw [h.sigma _ le_rfl]; exact elem_pos le_rfl hr)

theorem Principal.differential (h : Principal u p d r e) (hk : k ≤ n) (hr : ∀ i, 0 < r i)
    (Q : Hess n) (b : ℝ) :
    fderiv ℝ (speedAt k) (block u p d) (0,Q,b) =
      ∑ i, speedWeight k r i * (Q (e i) (e i) + b) := by
  have hd := (h.smooth hk hr).differentiableAt (by simp)
  have hh : HasFDerivAt (speedAt k) (fderiv ℝ (speedAt k) (block u p d))
      (vary (block u p d) Q b 0) := by rw [vary_zero]; exact hd.hasFDerivAt
  exact (hh.comp_hasDerivAt 0 (vary_deriv _ _ _)).unique (h.variation hk hr Q b)
end PrescribedLp.Spherical
