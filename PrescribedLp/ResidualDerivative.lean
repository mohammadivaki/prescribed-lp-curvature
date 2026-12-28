import PrescribedLp.Residual

/-! # Linearization of the auxiliary equation in the data and the support function -/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

variable {a : Pair n α} {b : Input n α} {q : ℝ}
  {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}


def deltaPower (q : ℝ) (s v g a b c : ℝ) :=
  ((a * q * s ^ (q - 1) * g + s ^ q * c) * v - s ^ q * g * b) / v ^ 2

theorem power_deriv (s v g a b c q : ℝ) (hs : 0 < s) (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => (s + t * a) ^ q * (g + t * c) / (v + t * b))
      (deltaPower q s v g a b c) 0 := by
  have ha (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have hd := ((ha s a).rpow_const (p:=q) (Or.inl (by simpa using hs.ne'))).fun_mul (ha g c)
  apply (hd.fun_div (ha v b) (by simpa using hv.ne')).congr_deriv
  simp [deltaPower]

set_option maxHeartbeats 850000

theorem Admissible.linearize (h : Admissible b) (hk : k ≤ n) (q : ℝ) (hα : 0 < α)
    (hα' : α ≤ 1) (hp : Principal b.2 p (b.1.1 p) r e) (w : Input n α) :
    fderiv ℝ (residual k q hα') b w p =
      deltaPower q (value b.2 p) (b.1.1 p) (b.1.2 p) (value w.2 p) (w.1.1 p) (w.1.2 p)
      - ∑ i, speedWeight k r i * (hessian w.2 p (e i) (e i) + w.1.1 p) := by
  let z (t : ℝ) := b + t • w
  have hz : HasDerivAt z w 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add b
    rw [one_smul] at hh
    exact hh
  have hd : HasFDerivAt (residual k q hα') (fderiv ℝ (residual k q hα') b) (z 0) := by
    rw [show z 0 = b from by simp [z]]
    exact ((h.smooth hk q hα').differentiableAt (by simp)).hasFDerivAt
  have ht := (HolderSpace.evalCLM p).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hz)
  have he := (power_deriv _ _ (b.1.2 p) (value w.2 p) (w.1.1 p) (w.1.2 p) q
    (h.support p) (h.data p).1).fun_sub
      (hp.variation hk (h.eigen_pos hp) (hessian w.2 p) (w.1.1 p))
  rw [← HolderSpace.evalCLM_apply]
  apply ht.unique
  apply he.congr_of_eventuallyEq
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), Admissible (z t) :=
    hz.continuousAt.eventually (by simpa [z] using h.nearby hα)
  filter_upwards [hh] with t ht'
  simp only [Function.comp_apply,HolderSpace.evalCLM_apply,ht'.residual_apply hk q hα']
  simp only [z,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,
    HolderSpace.add_apply,HolderSpace.smul_apply,smul_eq_mul,block,vary]

def partialSupport (k : ℕ) (q : ℝ) (hα : α ≤ 1) (b : Input n α) : Lin n α :=
  (fderiv ℝ (residual k q hα) b) ∘L ContinuousLinearMap.inr ℝ _ _

def zeroth (q : ℝ) (b : Input n α) : H n α ℝ :=
  q • compose (power (q-1)) (scalars b)

theorem Admissible.zeroth_apply (h : Admissible b) (q : ℝ) (p : RoundSphere n) :
    zeroth q b p = q * (value b.2 p ^ (q-1) * b.1.2 p / b.1.1 p) := by
  rw [zeroth,HolderSpace.smul_apply,(compose_local (h.power_smooth _)).2,scalars_apply]
  rfl

theorem Admissible.partial_apply (h : Admissible b) (hk : k ≤ n) (q : ℝ)
    (hα : 0 < α) (hα' : α ≤ 1) (hp : Principal b.2 p (b.1.1 p) r e) (w : C2 n α) :
    partialSupport k q hα' b w p = zeroth q b p * value w p -
      ∑ i, speedWeight k r i * (hessian w p (e i) (e i)) := by
  change fderiv ℝ (residual k q hα') b (0,w) p = _
  rw [h.linearize hk q hα hα' hp,h.zeroth_apply]
  simp only [Prod.fst_zero,Prod.snd_zero,HolderSpace.zero_apply,add_zero,deltaPower]
  have hv := (h.data p).1.ne'
  congr 1
  field_simp
  ring

end PrescribedLp.Spherical
