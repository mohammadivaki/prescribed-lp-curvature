import PrescribedLp.FourNorm

/-! # Realization of every even C⁴ function by a compatible four-jet -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
open PrescribedLp.Uniform
open scoped FourClass

theorem Ray.smooth_away {s : Ambient n → ℝ} {a : WithTop ℕ∞} (hr : Ray s)
    (hs : EK.Smooth a s) (hx : x ≠ 0) : ContDiffAt ℝ a s x := by
  let c := ‖x‖⁻¹
  have hc := inv_pos.mpr (norm_pos_iff.mpr hx)
  have he : ‖c • x‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have hd := (hs _ he).comp (f:=fun y => c • y) x (by fun_prop)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y => (hr.scale _ hc y).symm)

theorem scales_field {r : ℕ} (h : Scales r f) (hc : ∀ x, x ≠ 0 → ContinuousAt f x) :
    ∃ a : UniformField n Y, ∀ x, x ≠ 0 → field r a x = f x := by
  let a : UniformField n Y :=
    ⟨fun p => f p,continuous_iff_continuousAt.mpr fun p =>
      (hc _ (point_ne p)).comp (f:=fun p : RoundSphere n => p.val) (x:=p)
        continuous_subtypeVal.continuousAt⟩
  refine ⟨a,fun z hz => ?_⟩
  rw [field_eq _ _ hz]
  exact (h _ (norm_pos_iff.mpr hz) _ (point_ne (point z hz))).symm.trans
    (congrArg f (point_mul hz))

variable {w : Even n α}

theorem exists_four (h : EK.Smooth 4 (read n α w)) : ∃ u, down4 n α u = w := by
  let s := lift w.val
  let A := fderiv ℝ (fderiv ℝ s)
  let B := fderiv ℝ A
  let C := fderiv ℝ B
  have hr := lift_ray w.val
  have hA : Scales 2 A := fun _ ha _ hx => hr.second hx ha
  have ha (x) (hx : x ≠ 0) : ContDiffAt ℝ 2 A x :=
    ((hr.smooth_away h hx).fderiv_right (m:=3) le_rfl).fderiv_right le_rfl
  have hb (x) (hx : x ≠ 0) : ContDiffAt ℝ 1 B x := (ha x hx).fderiv_right le_rfl
  have hc (x) (hx : x ≠ 0) : ContDiffAt ℝ 0 C x := (hb x hx).fderiv_right le_rfl
  have hB := hA.deriv (fun _ hx => (ha _ hx).differentiableAt two_ne_zero)
  have hC := hB.deriv (fun _ hx => (hb _ hx).differentiableAt one_ne_zero)
  obtain ⟨b,hb'⟩ := scales_field hB (fun _ hx => (hb _ hx).continuousAt)
  obtain ⟨c,hc'⟩ := scales_field hC (fun _ hx => (hc _ hx).continuousAt)
  refine ⟨⟨(w,b,c),?_⟩,rfl⟩
  intro x hx
  change HasFDerivAt (radial 2 (hessian w.val)) (field 3 b x) x ∧
    HasFDerivAt (field 3 b) (field 4 c x) x
  rw [hb' _ hx,hc' _ hx]
  exact ⟨((ha _ hx).differentiableAt two_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => (second _ hy).symm),
    ((hb _ hx).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
      ((eventually_ne_nhds hx).mono fun _ hy => hb' _ hy)⟩

open Classical in
def promote (w : Even n α) : Even4 n α :=
  if h : ∃ u, down4 n α u = w then h.choose else 0

theorem promote_eq (h : EK.Smooth 4 (read n α w)) : down4 n α (promote w) = w := by
  have he := exists_four h
  rw [promote,dite_eq_left he]
  exact he.choose_spec

theorem promote_func (h : EK.Smooth 4 (read n α w)) :
    read4 n α (promote w) = read n α w := congrArg (read n α) (promote_eq h)

end PrescribedLp.Spherical
