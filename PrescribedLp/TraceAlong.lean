import PrescribedLp.JetConvergence
import PrescribedLp.FrameLimit

/-! # The trace inequality along a converging sequence of frames -/
open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 650000

open ChouWang
variable {X : ℕ → Ambient n} {e : ℕ → Fin n → Ambient n}
    {d : OrthonormalBasis (Fin n) ℝ (tang x)}

theorem MovingJet.sum_arc (h : MovingJet S s X x) (hx : ‖x‖ = 1)
    (ht : Tendsto X atTop (𝓝 x))
    (he : ∀ i, Tendsto (fun j => e j i) atTop (𝓝 (d i : Ambient n)))
    (hs : ∀ y, ‖y‖ = 1 → s y = u y) :
    Tendsto (fun j => ∑ i, Trace.second (S j) (X j) (e j i)) atTop
      (𝓝 (∑ i, Trace.second u x (d i))) := by
  apply tendsto_finsetSum
  intro i _
  have hh : s ∘ ChouWang.arc x (d i) = u ∘ ChouWang.arc x (d i) :=
    funext fun _ => hs _ (norm_arc hx (d.norm_eq_one i) (mem_tang.mp (d i).prop) _)
  have heq : Trace.second s x (d i) = Trace.second u x (d i) := by rw [Trace.second,hh]; rfl
  rw [← heq]
  exact h.arc ht (he i)

def shiftRhs (q : ℝ) (s v g : Ambient n → ℝ) (x : Ambient n) :=
  s x ^ q * (g x / v x)

theorem shiftRhs_smooth (q : ℝ) (hs : ContDiffAt ℝ 2 s x) (hv : ContDiffAt ℝ 2 v x)
    (hg : ContDiffAt ℝ 2 g x) (hs' : 0 < s x) (hv' : 0 < v x) :
    ContDiffAt ℝ 2 (shiftRhs q s v g) x :=
  (hs.rpow contDiffAt_const hs'.ne').mul (hg.div hv hv'.ne')

theorem MovingJet.rhs (q : ℝ) (hs : MovingJet S s X x)
    (hv : MovingJet V v X x) (hg : MovingJet G g X x)
    (hs' : 0 < s x) (hv' : 0 < v x)
    (hS : ∀ i, 0 < S i (X i)) (hV : ∀ i, 0 < V i (X i)) :
    MovingJet (fun i => shiftRhs q (S i) (V i) (G i)) (shiftRhs q s v g) X x := by
  let L (a : ℝ × ℝ × ℝ) := a.1 ^ q * (a.2.2 / a.2.1)
  have hl (a : ℝ × ℝ × ℝ) (ha : 0 < a.1) (hb : 0 < a.2.1) : ContDiffAt ℝ 2 L a :=
    (contDiffAt_fst.rpow contDiffAt_const ha.ne').mul
      (contDiffAt_snd.snd.div contDiffAt_snd.fst hb.ne')
  exact (hs.prod (hv.prod hg)).comp (φ:=L) (hl _ hs' hv') fun i => hl _ (hS i) (hV i)

theorem shiftRhs_eq (hs : Positive s) (k : ℕ) (p : ℝ) (f : Ambient n → ℝ)
    (hx : ‖x‖ = 1) :
    shiftRhs (exponent k p) (extend s) (annulus s) (annulus (rootDatum k f)) x =
      Trace.rhs k p (extend s) f x := by
  rw [shiftRhs,Trace.rhs,annulus_eq _ hx,annulus_eq _ hx,extend_eq _ hx,exponent,
    Real.rpow_add_one (hs x hx).ne',mul_assoc,mul_div_cancel₀ _ (hs x hx).ne']

theorem MovingJet.lap (h : MovingJet S s X x)
    (hd : ∀ i, ContDiffAt ℝ 3 (S i) (X i)) (hs : ContDiffAt ℝ 3 s x) :
    Tendsto (fun i => Trace.lap (S i) (X i)) atTop (𝓝 (Trace.lap s x)) :=
  (h.total hd hs).sub (tendsto_const_nhds.mul h.val)

end PrescribedLp
