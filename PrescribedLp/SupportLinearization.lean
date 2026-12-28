import PrescribedLp.SphereSchauder

/-! # The linearized operator on p. 10 -/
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

def linearized (k : ℕ) (q : ℝ) (v g s u : Ambient n → ℝ) (x : Ambient n) :=
  fderiv ℝ (speedAt k) (x,fderiv ℝ (fderiv ℝ s) x,v x)
    (0,fderiv ℝ (fderiv ℝ u) x,0) -
    q * (s x ^ (q-1) * g x / v x) * u x

theorem Admissible.linearized_apply (h : Admissible (d,U)) (hk : k ≤ n)
    (hm : Matches d v g) (hp : Principal U p (d.1 p) r e) (u : Ambient n → ℝ) :
    linearized k q v g (lift U) u p =
      (∑ i, speedWeight k r i * fderiv ℝ (fderiv ℝ u) p (e i) (e i)) -
        q * (lift U p ^ (q-1) * g p / v p) * u p := by
  rw [linearized,second_coe,← hm.shift,← block]
  rw [hp.differential hk (h.eigen_pos hp)]
  simp only [add_zero]

theorem Admissible.linearized_eq (h : Admissible (d,U)) (hk : k ≤ n)
    (q : ℝ) (hα : 0 < α) (hα' : α ≤ 1) (hm : Matches d v g) (W : C2 n α)
    (p : RoundSphere n) :
    partialSupport k q hα' (d,U) W p = -linearized k q v g (lift U) (lift W) p := by
  obtain ⟨r,e,hp⟩ := principal_exists U p (d.1 p)
  rw [h.partial_apply hk q hα hα' hp,h.zeroth_apply,h.linearized_apply hk hm hp,neg_sub]
  simp only [lift_coe,second_coe,hm.shift,hm.datum]

theorem ClassOn.of_same_ray (hu : ClassOn m β u) (hr : Ray u) (hs : Ray s)
    (he : ∀ p : RoundSphere n, u p = s p) : ClassOn m β s := by
  intro x hx
  apply (hu _ hx).congr
  filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
  have hn := norm_pos_iff.mpr hy
  conv_lhs => rw [← point_mul hy,hs.scale _ hn]
  conv_rhs => rw [← point_mul hy,hr.scale _ hn]
  exact (he _).symm

theorem symbol_holder (hs : ClassOn (m+2) β (lift U)) (hβ' : β ≤ 1)
    (hv : ClassOn m β v) :
    ClassOn m β (fun y => (y,fderiv ℝ (fderiv ℝ (lift U)) y,v y)) := by
  intro x hx
  have h₀ : HolderRegularAt m β (id : Ambient n → Ambient n) x :=
    HolderRegularAt.of_contDiff (NNReal.coe_le_coe.mpr hβ') contDiffAt_id
  exact h₀.prod ((hs _ hx).deriv.deriv.prod (hv _ hx))

theorem Admissible.coefficients_holder (h : Admissible (d,U)) (hk : k ≤ n)
    (hα : α ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1) (hm : Matches d v g)
    (hv : ClassOn m β v) (hs : ClassOn (m+2) β (lift U)) (i j : Idx n) :
    ClassOn m β (radial 0 (coefficients k hα (d,U) i j)) := by
  let F (x : Ambient n) : Block n := (x,fderiv ℝ (fderiv ℝ (lift U)) x,v x)
  have he (p : RoundSphere n) : blocks hα (d,U) p = F p := by
    rw [blocks_apply]
    simp only [block,F,second_coe,hm.shift]
  have hc : ClassOn m β (entry k i j ∘ F) := by
    intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    have hu := (h.entry_smooth hk hα i j p).self_of_nhds
    rw [he] at hu
    exact HolderRegularAt.smooth_comp (v:=entry k i j) (u:=F)
      (NNReal.coe_pos.mpr hβ) (NNReal.coe_le_coe.mpr hβ')
      (hu.of_le (by exact_mod_cast (show (m:ℕ∞)+1 ≤ ⊤ from le_top)))
      (symbol_holder hs hβ' hv _ hx)
  apply hc.radial hβ hβ'
  intro p
  rw [coefficients,(compose_local (h.entry_smooth hk hα i j)).2,he]
  rfl

end PrescribedLp.Spherical
