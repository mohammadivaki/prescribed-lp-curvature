import PrescribedLp.EvenJets

/-! # The chain rule for the logarithmic fixed point map -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {φ : ℝ → ℝ} {s : Ambient n → ℝ} {x : Ambient n}

def jetComp (φ : ℝ → ℝ) (j : Jet n) : Jet n :=
  let L := fderiv ℝ φ j.1
  let Q := fderiv ℝ (fderiv ℝ φ) j.1
  let P := j.2.1
  (φ j.1,L ∘L P,
    (ContinuousLinearMap.compL ℝ (Ambient n) ℝ ℝ L) ∘L j.2.2 +
    (ContinuousLinearMap.compL ℝ (Ambient n) ℝ ℝ).flip P ∘L (Q ∘L P))

theorem jetComp_eq (hs : ContDiffAt ℝ 2 s x) (hφ : ContDiffAt ℝ 2 φ (s x)) :
    jetComp φ (data s x) = data (φ ∘ s) x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (fderiv_comp _ (hφ.differentiableAt two_ne_zero)
      (hs.differentiableAt two_ne_zero)).symm
  · ext v w
    exact (deriv₂_comp hs hφ v w).symm

theorem jetComp_smooth (j : Jet n) (hφ : ContDiffAt ℝ ∞ φ j.1) :
    ContDiffAt ℝ ∞ (jetComp φ) j := by
  have hc := hφ.comp j contDiffAt_fst
  have hd := (hφ.fderiv_right (m:=∞) (by simp)).comp j contDiffAt_fst
  have hh := ((hφ.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞)
    (by simp)).comp j contDiffAt_fst
  have hp : ContDiffAt ℝ ∞ (fun z : Jet n => z.2.1) j := contDiffAt_fst.comp j contDiffAt_snd
  have hq : ContDiffAt ℝ ∞ (fun z : Jet n => z.2.2) j := contDiffAt_snd.comp j contDiffAt_snd
  let B := ContinuousLinearMap.compL ℝ (Ambient n) ℝ ℝ
  exact hc.prodMk ((hd.clm_comp hp).prodMk
    (((B.contDiff.contDiffAt.comp j hd).clm_comp hq).add
      ((B.flip.contDiff.contDiffAt.comp j hp).clm_comp (hh.clm_comp hp))))

def logView (u : C2 n α) : H n α (Jet n) := compose (jetComp Real.log) u.val

theorem logView_smooth {u : C2 n α} (hu : Positive (lift u)) :
    ContDiffAt ℝ ∞ (logView (n:=n) (α:=α)) u ∧
    ∀ p : RoundSphere n, logView u p = data (Real.log ∘ lift u) p := by
  have hpos (p : RoundSphere n) : 0 < (u.val p).1 := by
    rw [jet_at]
    exact hu _ (norm_sphere_point p)
  have he (p : RoundSphere n) : SmoothNear (jetComp Real.log) (u.val p) := by
    have hh : ∀ᶠ j : Jet n in 𝓝 (u.val p), 0 < j.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (hpos p))
    exact hh.mono fun j hj => jetComp_smooth j (Real.contDiffAt_log.mpr hj.ne')
  obtain ⟨hc,hh⟩ := compose_local he
  refine ⟨hc.comp u (space n α).subtypeL.contDiff.contDiffAt,fun p => ?_⟩
  rw [logView,hh,jet_at]
  exact jetComp_eq (lift_reg u (point_ne p)) (Real.contDiffAt_log.mpr (hu _ (norm_sphere_point p)).ne')

theorem view_log {w : Even n α} {u : C2 n α} (hu : Positive (lift u))
    (hw : ∀ x, ‖x‖ = 1 → Real.log (lift u x) = read n α w x) :
    view n α w = logView u := by
  ext p : 1
  rw [view_apply,(logView_smooth hu).2]
  have he : read n α w =ᶠ[𝓝 p.val] Real.log ∘ lift u := by
    filter_upwards [eventually_ne_nhds (point_ne p)] with x hx
    change lift w.val x = Real.log (lift u x)
    rw [lift_point w.val hx,lift_point u hx,← lift_coe,← lift_coe]
    exact (hw _ (norm_sphere_point _)).symm
  exact Prod.ext he.eq_of_nhds (Prod.ext he.fderiv_eq he.fderiv.fderiv_eq)

end PrescribedLp.Spherical
