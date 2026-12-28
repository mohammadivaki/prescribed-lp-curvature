import PrescribedLp.SupportLinearization

/-! # The Hölder estimate at the exponent of the right hand side -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}


theorem ClassOn.lower {j : ℕ} (h : ClassOn m β f) (hβ : β ≤ 1) (hj : j ≤ m) :
    ClassOn j β f := by
  rcases hj.eq_or_lt with rfl|hj
  · exact h
  exact ClassOn.of_smooth (NNReal.coe_le_coe.mpr hβ) fun _ hx => (h _ hx).cont.of_le
    (by exact_mod_cast (show j+1 ≤ m from hj))

theorem Admissible.zeroth_holder (h : Admissible (d,U)) (q : ℝ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hm : Matches d v g)
    (hv : ClassOn m β v) (hg : ClassOn m β g) (hs : ClassOn (m+2) β (lift U)) :
    ClassOn m β (radial 2 (zeroth q (d,U))) := by
  let F (x : Ambient n) : Scalars := (lift U x,v x,g x)
  have he (p : RoundSphere n) : scalars (d,U) p = F p := by
    rw [scalars_apply]
    simp only [F,lift_coe,hm.shift,hm.datum]
  have hc : ClassOn m β ((fun z => q * power (q-1) z) ∘ F) := by
    intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    have hu := (h.power_smooth (q-1) p).self_of_nhds
    rw [he] at hu
    exact HolderRegularAt.smooth_comp (v:=fun z => q * power (q-1) z) (u:=F)
      (NNReal.coe_pos.mpr hβ) (NNReal.coe_le_coe.mpr hβ')
      (contDiffAt_const.mul (hu.of_le (by exact_mod_cast (show (m:ℕ∞)+1 ≤ ⊤ from le_top))))
      (((hs.lower hβ' (by omega : m ≤ m+2)) x hx).prod ((hv _ hx).prod (hg _ hx)))
  apply hc.radial hβ hβ'
  intro p
  rw [h.zeroth_apply]
  simp only [Function.comp_apply,F,power,hm.shift,hm.datum,lift_coe]

theorem Admissible.linear_regular (h : Admissible (d,U)) (hk0 : 0 < k) (hk : k ≤ n)
    (hq : 0 < q) (hα : 0 < α) (hα' : α ≤ 1) (hβ : 0 < β) (hβ' : β < 1)
    (hm : Matches d v g) (hv : ClassOn m β v) (hg : ClassOn m β g)
    (hs : ClassOn (m+2) β (lift U)) (hf : ClassOn m β f)
    (hw : EK.Smooth (m+2) (lift W))
    (he : ∀ p : RoundSphere n, linearized k q v g (lift U) (lift W) p = f p) :
    ClassOn (m+2) β (lift W) := by
  apply (h.represents hk0 hk hq hα hα').higher hβ hβ' hw
    (h.coefficients_holder hk hα' hβ hβ'.le hm hv hs)
    (h.zeroth_holder q hβ hβ'.le hm hv hg hs)
  have hf' : ClassOn m β (fun y => -f y) := fun _ hx =>
    HolderRegularAt.smooth_comp (u:=f) (v:=fun t : ℝ => -t)
      (NNReal.coe_pos.mpr hβ) (NNReal.coe_le_coe.mpr hβ'.le)
      contDiffAt_id.neg (hf _ hx)
  apply hf'.radial hβ hβ'.le
  intro p
  rw [h.linearized_eq hk q hα hα' hm,he]

end PrescribedLp.Spherical
