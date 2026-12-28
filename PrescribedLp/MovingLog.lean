import PrescribedLp.LogSupport

/-! # The Hessian of the logarithm in rotated coordinates -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}


variable {k : ℕ} {q : ℝ} {v g : Ambient n → ℝ} {x : Ambient n}
    {u : C2 n α} {l : Even n α} {w : C2 n β}

set_option maxHeartbeats 720000

def rotatedLog (p : RoundSphere n) (z : Ambient n × C2 n β) : Hess n :=
  (‖z.1‖⁻¹ ^ 2 : ℝ) • transform (unturn p z.1) (logView z.2 p).2.2

theorem rotatedLog_smooth (p : RoundSphere n) (hw : Positive (lift w)) :
    ContDiffAt ℝ ∞ (rotatedLog p) (p.val,w) := by
  let L : H n β (Jet n) →L[ℝ] Hess n := (HolderSpace.evalCLM p) ∘L hessL
  have hh : ContDiffAt ℝ ∞ (fun w : C2 n β => (logView w p).2.2) w := by
    have hc := L.contDiff.contDiffAt.comp w (logView_smooth hw).1
    have he (v : C2 n β) : (logView v p).2.2 = L (logView v) := (hessL_apply _ p).symm
    exact hc.congr_of_eventuallyEq (Eventually.of_forall he)
  have hr := (unturn_smooth p).comp (p.val,w) contDiffAt_fst
  have ht := (transform_smooth n).contDiffAt.comp (p.val,w)
    (hr.prodMk (hh.comp (p.val,w) contDiffAt_snd))
  exact (((contDiffAt_fst.norm ℝ (point_ne p)).inv
    (norm_ne_zero_iff.mpr (point_ne p))).pow 2).smul ht

theorem log_hessian_eq (hu : Auxiliary k q v g (lift u)) (hv : Positive v)
    (hg : Positive g) (hl : LogRep u l) (hk : k ≤ n) (hq : 0 < q)
    (hβα : β ≤ α) (p : RoundSphere n) (hx : x ≠ 0)
    (hw : Auxiliary k q (v ∘ turn p x) (g ∘ turn p x) (lift w)) :
    fderiv ℝ (fderiv ℝ (read n α l)) x = rotatedLog p (x,w) := by
  have hu' : Auxiliary k q v g (lift (inclusion hβα u)) := by rwa [inclusion_lift]
  let A := rotation p x
  have hn (z : Ambient n) (hz : z ≠ 0) : asMap A z ≠ 0 :=
    norm_ne_zero_iff.mp ((A.norm_map z).trans_ne (norm_ne_zero_iff.mpr hz))
  have he : Real.log ∘ lift w =ᶠ[𝓝 p.val] read n α l ∘ asMap A := by
    filter_upwards [eventually_ne_nhds (point_ne p)] with z hz
    have hh := lifted_equality hu' hv hg hk hq A hw hz
    rw [inclusion_lift] at hh
    simp only [Function.comp_apply,hh]
    exact hl.ne_zero (hn z hz)
  have hr : fderiv ℝ (fderiv ℝ (read n α l)) (A p) =
      transform (asMap A.symm) (logView w p).2.2 := by
    rw [(logView_smooth hw.2.1).2]
    change _ = transform _ (fderiv ℝ (fderiv ℝ (Real.log ∘ lift w)) p)
    rw [he.fderiv.fderiv_eq]
    ext a b
    rw [transform_apply,deriv₂_comp (asMap A).contDiff.contDiffAt
      (show ContDiffAt ℝ 2 (read n α l) (asMap A p) from lift_reg l.val (hn _ (point_ne p)))]
    simp [ContinuousLinearMap.fderiv]
  unfold A at hr
  rw [rotation_point p hx] at hr
  have hs := (lift_ray l.val).second (point_ne (point x hx)) (norm_pos_iff.mpr hx)
  rw [point_mul hx] at hs
  rw [show read n α l = lift l.val from rfl,hs]
  exact congrArg ((‖x‖⁻¹ ^ 2 : ℝ) • ·) hr

end PrescribedLp.Spherical
