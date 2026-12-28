import PrescribedLp.ResponseRegularity

/-! # Invertibility of the linearization in Theorem 3.3 -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 1100000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}


theorem representation_linearized (hs : ∀ y, y ≠ 0 → lift U y = s y)
    (hu : ∀ y, y ≠ 0 → lift W y = u y) (k : ℕ) (q : ℝ) (v g : Ambient n → ℝ)
    (p : RoundSphere n) : linearized k q v g (lift U) (lift W) p = linearized k q v g s u p := by
  have he : lift U =ᶠ[𝓝 p.val] s := (eventually_ne_nhds (point_ne p)).mono hs
  have he' : lift W =ᶠ[𝓝 p.val] u := (eventually_ne_nhds (point_ne p)).mono hu
  rw [linearized,linearized,he.fderiv.fderiv_eq,he'.fderiv.fderiv_eq,
    hs _ (point_ne p),hu _ (point_ne p)]

theorem Solves.linearized_unique (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α ≤ 1) (hm : Matches d v g)
    (hU : ∀ y, y ≠ 0 → lift U y = s y)
    (he : ∀ p : RoundSphere n, linearized k q v g s (lift W) p = f p)
    (hu : Ray u) (hu' : EK.Smooth 3 u)
    (hf : ∀ p : RoundSphere n, linearized k q v g s u p = f p) :
    ∀ p : RoundSphere n, u p = lift W p := by
  obtain ⟨Y,hY⟩ := hu.exists_lift_smooth hα' hu'
  have ha := h.admissible (hk0.trans_le hk)
  have hlin : partialSupport k q hα' (d,U) Y = partialSupport k q hα' (d,U) W := by
    apply HolderSpace.ext
    intro p
    have hu₁ := (representation_linearized hU hY k q v g p).trans (hf p)
    have hu₂ := (representation_linearized (W:=W) (u:=lift W) hU
      (fun _ _ => rfl) k q v g p).trans (he p)
    exact (ha.linearized_eq hk q hα hα' hm Y p).trans
      ((congrArg Neg.neg (hu₁.trans hu₂.symm)).trans
        (ha.linearized_eq hk q hα hα' hm W p).symm)
  have heq : Y = W := (ha.elliptic hk0 hk hq hα hα').injective hlin
  intro p
  rw [← heq,hY _ (point_ne p)]

theorem Solves.linearized_solution (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hm : Matches d v g)
    (hv : ClassOn 3 β v) (hg : ClassOn 3 β g) (hs : ClassOn 5 β (lift U)) (hf : ClassOn 3 β f) :
    ∃ W : C2 n α, ClassOn 5 β (lift W) ∧
      ∀ p : RoundSphere n, linearized k q v g (lift U) (lift W) p = f p := by
  have hn := hk0.trans_le hk
  have hl := hαβ.trans hβ
  have hh := hα.trans hαβ
  have hp := h.2.2.1
  have hζ := force_holder q hs hv hf hh hβ.le hp
  obtain ⟨ζ,hz⟩ := scalar_lift (u:=force q (lift U) v f) hl.le fun _ hx =>
    (hζ _ hx).cont.of_le (by norm_num)
  let W := response k q d ζ
  have he (p : RoundSphere n) : linearized k q v g (lift U) (lift W) p = f p := by
    rw [h.response_eq hk0 hk hq hα hl hm,hz,force]
    have hvp := (h.1.positive hm).1 _ (norm_sphere_point p)
    have hsp := Real.rpow_pos_of_pos (hp _ (norm_sphere_point p)) q
    field_simp
  have hc := h.response_regular hk0 hk hq hα hαβ hβ.le hm hv hg hζ hz
  have hr := (h.admissible hn).linear_regular hk0 hk hq hα hl.le hh hβ hm hv hg hs hf
    (W:=W) (fun _ hx => (hc _ hx).cont) he
  exact ⟨W,hr,he⟩

/-- At every admissible C^{5,β} solution of (3.2), the linearization
maps C^{5,β} bijectively onto C^{3,β}, for 0 < β < 1. Functions are
extended homogeneously with degree zero away from the origin. -/
theorem linearized_invertible (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hβ : 0 < β) (hβ' : β < 1) (hv : Positive v) (hg : Positive g)
    (hv' : ClassOn 3 β v) (hg' : ClassOn 3 β g) (hs : ClassOn 5 β s)
    (hr : Ray s) (h : Auxiliary k q v g s) (hf : ClassOn 3 β f) :
    ∃ u, Ray u ∧ ClassOn 5 β u ∧ (∀ p : RoundSphere n, linearized k q v g s u p = f p) ∧
      ∀ w, Ray w → EK.Smooth 3 w → (∀ p : RoundSphere n, linearized k q v g s w p = f p) →
        ∀ p : RoundSphere n, w p = u p := by
  obtain ⟨α,hα,hαβ⟩ := exists_between hβ
  have hl := hαβ.le.trans hβ'.le
  obtain ⟨U,hU⟩ := hr.exists_lift_smooth hl (fun _ hx => (hs _ hx).cont.of_le (by norm_num))
  obtain ⟨d,hd⟩ := hv'.matches (m:=2) hg' hl
  have hu := hd.solves (u:=U) (hk0.trans_le hk) hk hl hv hg h (fun p => hU _ (point_ne p))
  have hs' := hs.of_same_ray hr (lift_ray U) fun p => (hU _ (point_ne p)).symm
  obtain ⟨W,hW,he⟩ := hu.linearized_solution hk0 hk hq hα hαβ hβ' hd hv' hg' hs' hf
  have he' (p : RoundSphere n) : linearized k q v g s (lift W) p = f p :=
    (representation_linearized (W:=W) hU (fun _ _ => rfl) k q v g p).symm.trans (he p)
  exact ⟨lift W,lift_ray W,hW,he',fun _ => hu.linearized_unique hk0 hk hq hα hl hd hU he'⟩

end PrescribedLp.Spherical
