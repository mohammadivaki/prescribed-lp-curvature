import PrescribedLp.Coefficients
import PrescribedLp.ResidualDerivative
import PrescribedLp.LinearExistence
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Openness and smooth dependence in (3.3) -/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

variable {a : Pair n α} {b : Input n α} {q : ℝ}
  {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}

variable {v g s : Ambient n → ℝ}

theorem Admissible.represents (h : Admissible b) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α ≤ 1) :
    Represents (partialSupport k q hα' b) (coefficients k hα' b) (zeroth q b) := by
  refine ⟨?_,?_,?_,h.uniform hk0 hk hα'⟩
  · intro w p
    obtain ⟨r,e,hp⟩ := principal_exists b.2 p (b.1.1 p)
    rw [h.partial_apply hk q hα hα' hp,h.contract_eq hk hα' hp,hessian_normal_zero,zero_add]
  · intro p
    rw [h.zeroth_apply]
    exact mul_pos hq (div_pos (mul_pos (Real.rpow_pos_of_pos (h.support p) _) (h.data p).2)
      (h.data p).1)
  · intro p Q hQ
    obtain ⟨r,e,hp⟩ := principal_exists b.2 p (b.1.1 p)
    rw [h.contract_eq hk hα' hp]
    exact add_nonpos (hQ _) (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (speedWeight_pos hk0 hk (h.eigen_pos hp) i).le (hQ _))

theorem Admissible.elliptic (h : Admissible b) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α ≤ 1) : Elliptic (partialSupport k q hα' b) :=
  ⟨_,_,h.represents hk0 hk hq hα hα'⟩

def unpack (u : H n α ℝ) : Ambient n → ℝ := sphereExtend (u : RoundSphere n → ℝ)

@[simp] theorem unpack_apply (u : H n α ℝ) (p : RoundSphere n) : unpack u p = u p :=
  sphereExtend_coe _ _

structure Matches (a : Pair n α) (v g : Ambient n → ℝ) : Prop where
  shift : ∀ p : RoundSphere n, a.1 p = v p
  datum : ∀ p : RoundSphere n, a.2 p = g p

theorem matches_unpack (a : Pair n α) : Matches a (unpack a.1) (unpack a.2) :=
  ⟨fun _ => (unpack_apply _ _).symm,fun _ => (unpack_apply _ _).symm⟩

theorem Matches.positive (m : Matches a v g) (hv : Positive v) (hg : Positive g) : pairPos a :=
  fun p => by rw [m.shift,m.datum]; exact ⟨hv _ (norm_sphere_point p),hg _ (norm_sphere_point p)⟩

theorem pairPos.positive (h : pairPos a) (m : Matches a v g) : Positive v ∧ Positive g := by
  constructor
  · intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (h p).1.trans_eq (m.shift p)
  · intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (h p).2.trans_eq (m.datum p)

def Solves (k : ℕ) (q : ℝ) (a : Pair n α) (u : C2 n α) : Prop :=
  pairPos a ∧ Auxiliary k q (unpack a.1) (unpack a.2) (lift u)

theorem Solves.admissible (h : Solves k q a u) (hn : 0 < n) : Admissible (a,u) :=
  Admissible.of_auxiliary hn h.1 (matches_unpack a).shift h.2

theorem Solves.auxiliary (h : Solves k q a u) (hn : 0 < n) (hk : k ≤ n)
    (hα' : α ≤ 1) (m : Matches a v g) : Auxiliary k q v g (lift u) := by
  have ha := h.admissible hn
  have m' := matches_unpack a
  exact (ha.iff_zero hk hα' m.shift m.datum).mpr ((ha.iff_zero hk hα' m'.shift m'.datum).mp h.2)

theorem Matches.solves (m : Matches a v g) (hn : 0 < n) (hk : k ≤ n)
    (hα' : α ≤ 1) (hv : Positive v) (hg : Positive g) (hs : Auxiliary k q v g s)
    (hu : ∀ p : RoundSphere n, lift u p = s p) : Solves k q a u := by
  have h := hs.replace_support (lift_regular u)
    (fun x hx => (hu ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩).symm)
  have ha := Admissible.of_auxiliary hn (m.positive hv hg) m.shift h
  have m' := matches_unpack a
  exact ⟨ha.data,(ha.iff_zero hk hα' m'.shift m'.datum).mpr
    ((ha.iff_zero hk hα' m.shift m.datum).mp h)⟩

theorem Solves.unique {w : C2 n α} (hu : Solves k q a u) (hw : Solves k q a w)
    (hk : k ≤ n) (hq : 0 < q) : u = w := by
  obtain ⟨hv,hg⟩ := hu.1.positive (matches_unpack a)
  exact ext fun p => hu.2.unique hw.2 hk hq hv hg _ (norm_sphere_point p)

open Classical in
def solve (k : ℕ) (q : ℝ) (a : Pair n α) : C2 n α :=
  if h : ∃ u, Solves k q a u then h.choose else 0

theorem Solves.eq (h : Solves k q a u) (hk : k ≤ n) (hq : 0 < q) : solve k q a = u := by
  have he : ∃ w, Solves k q a w := ⟨u,h⟩
  rw [solve,dite_eq_left he]
  exact Solves.unique he.choose_spec h hk hq

theorem Solves.implicit (h : Solves k q a u) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) :
    ContDiffAt ℝ ∞ (solve (α:=α) k q) a ∧
      ∀ᶠ c in 𝓝 a, Solves k q c (solve k q c) := by
  have ha := h.admissible (hk0.trans_le hk)
  have hd := ha.smooth hk q hα'.le
  have hz := (ha.iff_zero hk hα'.le (matches_unpack a).shift (matches_unpack a).datum).mp h.2
  have hi := (ha.elliptic hk0 hk hq hα hα'.le).invertible hα hα'
  unfold partialSupport at hi
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hd.implicitFunction hn hi
  have hp : ψ a = u := hd.implicitFunction_apply_self hn hi
  have hψ : ContDiffAt ℝ ∞ ψ a := hd.contDiffAt_implicitFunction hn hi
  have hv : ∀ᶠ c in 𝓝 a, Admissible (c,ψ c) :=
    (continuousAt_id.prodMk_nhds hψ.continuousAt).eventually (by
      change ∀ᶠ b in 𝓝 (a,ψ a), Admissible b
      rw [hp]
      exact ha.nearby hα)
  have hs : ∀ᶠ c in 𝓝 a, Solves k q c (ψ c) := by
    filter_upwards [hv,hd.eventually_apply_implicitFunction hn hi] with c hc hc'
    exact ⟨hc.data,(hc.iff_zero hk hα'.le (matches_unpack c).shift (matches_unpack c).datum).mpr
      (hc'.trans hz)⟩
  exact ⟨hψ.congr_of_eventuallyEq (hs.mono fun _ hc => hc.eq hk hq),
    hs.mono fun c hc => by rw [hc.eq hk hq]; exact hc⟩

end PrescribedLp.Spherical
