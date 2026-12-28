import PrescribedLp.GuanApproxConvolution
import PrescribedLp.SmoothingData
import PrescribedLp.UniformRoot

/-! # Smooth even approximations for the theorem quoted on p. 2 -/

open Filter Metric Topology Set MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff Convolution
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Spherical Approximation PrescribedLp.Uniform

variable {n : ℕ} {g : Ambient n → ℝ}
set_option maxHeartbeats 650000

/-- The extension is C¹ and its derivative is Lipschitz near the unit sphere.
The second derivatives of the mollifications have a common bound there. -/
theorem guan_raw (hg : Positive g) (he : SymmetricData g) (hd : ClassOn 1 1 g) :
    ∃ (a M : ℝ) (U : ℕ → Ambient n → ℝ), 0 < a ∧ 0 < M ∧
      (∀ j, RawField (U j) a M) ∧ (∀ j, SymmetricData (U j)) ∧
      (∀ j, ContDiff ℝ ∞ (U j)) ∧ Pointwise U g := by
  have hh : ContDiff ℝ 1 (annulus g) :=
    annulus_regular (m:=1) (fun x hx => (hd x hx).cont)
  have hc := annulus_compact g
  have hc' := hh.continuous_fderiv one_ne_zero
  have hr : ClassOn 1 (1:ℝ≥0) g := by simpa
  have hf : ClassOn 0 1 (fderiv ℝ (annulus g)) := by
    intro x hx
    have hu : HolderRegularAt (0+1) 1 (annulus g) x := by
      simpa using ((hr.normalize zero_lt_one le_rfl) x hx).congr (annulus_near g hx)
    exact hu.deriv
  obtain ⟨B,δ,hB,hδ,hb⟩ := mollify_derivative_bound hc' hf
  obtain ⟨y,hy,hmin⟩ := sphere_min (f:=g) fun x hx => (hd x hx).cont.continuousAt
  have ha := hg y hy
  let D (x : Ambient n) := |annulus g x| + ‖fderiv ℝ (annulus g) x‖ + 1
  have hD : Continuous D := (hh.continuous.abs.add hc'.norm).add continuous_const
  obtain ⟨z,_,hmax⟩ := sphere_max fun x _ => hD.continuousAt (x:=x)
  have hD' : 0 < D z := by unfold D; positivity
  let M := max (D z) B
  have ht (j : ℕ) : ∃ φ : ContDiffBump (0:Ambient n), φ.rOut ≤ δ ∧
      (∀ x, dist (mollify φ (annulus g) x) (annulus g x) ≤ tolerance (g y) j) ∧
      (∀ x, dist (mollify φ (fderiv ℝ (annulus g)) x) (fderiv ℝ (annulus g) x) ≤ 1) := by
    obtain ⟨a,ha',hr'⟩ := small_error hh.continuous hc (tolerance_pos ha j)
    obtain ⟨b,hb',hs⟩ := small_error hc' (hc.fderiv ℝ) zero_lt_one
    let d := min δ (min a b)
    have h : 0 < d := lt_min hδ (lt_min ha' hb')
    let φ : ContDiffBump (0:Ambient n) := ⟨d/2,d,half_pos h,half_lt_self h⟩
    exact ⟨φ,min_le_left _ _,hr' φ ((min_le_right _ _).trans (min_le_left _ _)),
      hs φ ((min_le_right _ _).trans (min_le_right _ _))⟩
  choose φ hφ hh₀ hh₁ using ht
  let U (j) := mollify (φ j) (annulus g)
  have hU (j) : ContDiff ℝ ∞ (U j) := mollify_smooth _ hh.continuous
  have hlim (j) (x : Ambient n) (hx : ‖x‖ = 1) :
      dist (U j x) (g x) ≤ tolerance (g y) j := by
    simpa only [annulus_eq _ hx] using hh₀ j x
  refine ⟨g y/2,M,U,half_pos ha,hD'.trans_le (le_max_left _ _),?_,
    fun j => mollify_even (φ j) (annulus_even he),hU,?_⟩
  · intro j
    refine ⟨?_,?_,?_⟩
    · intro x hx
      have hl := (hlim j x hx).trans (min_le_left _ _)
      rw [Real.dist_eq] at hl
      linarith only [(abs_le.mp hl).1,hmin x hx]
    · intro x hx
      have h := close_bound (hh₀ j x) (tolerance_le _ _)
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
      refine h.trans ((le_trans ?_ (hmax _ hx)).trans (le_max_left _ _))
      unfold D
      linarith only [norm_nonneg (fderiv ℝ (annulus g) x)]
    intro x hx
    refine ⟨(hU j).contDiffAt.of_le (by simp),?_,?_⟩
    · rw [show U j = mollify (φ j) (annulus g) from rfl,mollify_deriv _ hh hc]
      refine (close_bound (hh₁ j x) le_rfl).trans
        ((le_trans ?_ (hmax _ hx)).trans (le_max_left _ _))
      unfold D
      linarith only [abs_nonneg (annulus g x)]
    rw [show U j = mollify (φ j) (annulus g) from rfl,mollify_deriv _ hh hc]
    exact (hb _ (hφ j) _ hx).trans (le_max_right _ _)
  · intro x hx
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tolerance_tendsto ha) (fun j => dist_nonneg) (fun j => hlim j x hx))

/-- The radial representatives are even, have a common positive lower bound
and are uniformly bounded in C². -/
theorem guan_approx (hg : Positive g) (he : SymmetricData g) (hd : ClassOn 1 1 g) :
    ∃ (a M : ℝ) (G : ℕ → Ambient n → ℝ), 0 < a ∧ 0 < M ∧
      (∀ j, Datum 2 (G j) a M) ∧ (∀ j, SymmetricData (G j)) ∧
      (∀ j, EK.Smooth 4 (G j)) ∧ Pointwise G g := by
  obtain ⟨a,M,U,ha,hM,hU,hu,hd',ht⟩ := guan_raw hg he hd
  obtain ⟨B,hB,hJ⟩ := normalized_jet_bound n (by positivity : 0 < 2*M)
  let G (j) := U j ∘ NormedSpace.normalize
  have heq (j) (x : Ambient n) (hx : ‖x‖ = 1) : G j x = U j x := by
    simp [G,NormedSpace.normalize,hx]
  refine ⟨a,max M B,G,ha,hB.trans_le (le_max_right _ _),?_,?_,?_,?_⟩
  · intro j
    have hr : Ray (G j) := normalized_ray (s:=U j)
      (fun _ _ => (hd' j).contDiffAt.of_le (by simp))
    refine ⟨bound_of_jet hr ?_ ?_,fun x hx => ((hU j).lower _ hx).trans_eq (heq j x hx).symm⟩
    · intro x hx
      rw [heq j x hx]
      exact ((hU j).val _ hx).trans (le_max_left _ _)
    · exact fun x hx => (hJ _ (hU j).field.toBounds _ hx).mono (le_max_right _ _)
  · intro j x hx
    rw [heq j x hx,heq j (-x) ((norm_neg x).trans hx),hu j _ hx]
  · intro j x hx
    have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    have h : ContDiffAt ℝ 4 NormedSpace.normalize x :=
      ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
    exact ((hd' j).contDiffAt.of_le (by simp)).comp x h
  · intro x hx
    exact (ht x hx).congr' (Eventually.of_forall fun j => (heq j x hx).symm)

end PrescribedLp
