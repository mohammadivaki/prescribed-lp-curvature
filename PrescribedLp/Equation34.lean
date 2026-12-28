import PrescribedLp.Conjugacy
import PrescribedLp.UnitDerivative

/-! # The linearization on p. 12 and (3.4) on the even C⁴ space -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}
    {v e : C4 n α} {A : C4 n α →L[ℝ] C4 n α}
open scoped Manifold
open InnerProductSpace
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

def jet4 (n : ℕ) (α : ℝ≥0) : C4 n α →L[ℝ] C2 n α :=
  (even n α).subtypeL ∘L embed4 n α

def scalar4 (n : ℕ) (α : ℝ≥0) : C4 n α →L[ℝ] H n α ℝ :=
  samples n α ∘L embed4 n α

theorem scalar4_eval (w : C4 n α) (p : RoundSphere n) :
    scalar4 n α w p = realize4 n α w p := samples_apply _ _

theorem jet4_eval (w : C4 n α) (p : RoundSphere n) :
    value (jet4 n α w) p = realize4 n α w p := (lift_coe _ _).symm

theorem Problem.graph4_zero (h : Problem k q g d) (hv : Within4 (Ioi 0) v) :
    residual k q h.alpha'.le (graph4 k q d v) = 0 := by
  have hs := h.tilde_solves hv
  have hm := matches_unpack (data4 v)
  exact ((hs.admissible h.hn).iff_zero h.k_le h.alpha'.le hm.shift hm.datum).mp hs.2

theorem Problem.graph4_deriv (h : Problem k q g d) (hv : Within4 (Ioi 0) v)
    (hd : HasFDerivAt (tilde k q d) A v) (w : C4 n α) :
    fderiv ℝ (residual k q h.alpha'.le) (graph4 k q d v)
      ((scalar4 n α w,0),jet4 n α (A w)) = 0 := by
  let L := ((scalar4 n α).prod (0 : C4 n α →L[ℝ] H n α ℝ)).prod (jet4 n α ∘L A)
  have hc : HasFDerivAt data4 ((scalar4 n α).prod (0 : C4 n α →L[ℝ] H n α ℝ)) v :=
    (scalar4 n α).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
  have hL : HasFDerivAt (graph4 k q d) L v :=
    hc.prodMk ((jet4 n α).hasFDerivAt.comp v hd)
  have ha : Admissible (graph4 k q d v) := (h.tilde_solves hv).admissible h.hn
  have hh := ((ha.smooth h.k_le q h.alpha'.le).differentiableAt
    (by simp)).hasFDerivAt.comp v hL
  have he : residual k q h.alpha'.le ∘ graph4 k q d =ᶠ[𝓝 v] fun _ => 0 :=
    (hv.near isOpen_Ioi).mono fun _ hu => h.graph4_zero hu
  exact DFunLike.congr_fun (hh.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)) w

/-- Linearization at any positive v, in a principal frame. -/
theorem Problem.tilde_linearization (h : Problem k q g d) (hv : Within4 (Ioi 0) v)
    (hd : HasFDerivAt (tilde k q d) A v) (w : C4 n α) (p : RoundSphere n)
    {r : Fin n → ℝ} {a : OrthonormalBasis (Fin n) ℝ (tang p.val)}
    (hp : Principal (jet4 n α (tilde k q d v)) p (realize4 n α v p) r a) :
    let s := realize4 n α (tilde k q d v) p
    let y := realize4 n α v p
    let η := realize4 n α w p
    ∑ i, speedWeight k r i * (hessian (jet4 n α (A w)) p (a i) (a i) + η) =
      q * s ^ (q-1) * realize4 n α (A w) p / y - s ^ q * η / y^2 := by
  let b := graph4 k q d v
  have ha : Admissible b := (h.tilde_solves hv).admissible h.hn
  have hv' : b.1.1 p = realize4 n α v p := scalar4_eval _ _
  have hg' : b.1.2 p = 1 := rfl
  have hs : value b.2 p = realize4 n α (tilde k q d v) p := jet4_eval _ _
  have hp' : Principal b.2 p (b.1.1 p) r a := by rw [hv']; exact hp
  have he := ha.linearize h.k_le q h.alpha h.alpha'.le hp' ((scalar4 n α w,0),jet4 n α (A w))
  unfold b at he hv' hg' hs
  rw [h.graph4_deriv hv hd,HolderSpace.zero_apply,hv',hg',hs,jet4_eval,scalar4_eval] at he
  dsimp only
  rw [← sub_eq_zero.mp he.symm]
  have hpos : 0 < realize4 n α v p := hv p
  unfold deltaPower
  field_simp
  ring

/-- Equation (3.4). The derivative here is the derivative with respect to v. -/
theorem Problem.tilde_eq_3_4 (h : Problem k q g d)
    (he : ∀ p : RoundSphere n, realize4 n α e p = 1)
    (hd : HasFDerivAt (tilde k q d) A e) (w : C4 n α) (p : RoundSphere n) :
    q * restrictSphere (realize4 n α) (A w) p -
      (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (restrictSphere (realize4 n α) (A w)) p =
      ((1 / (n:ℝ)) * n + 1) * restrictSphere (realize4 n α) w p := by
  have ha : Admissible (graph4 k q d e) := (h.tilde_solves (at_one he)).admissible h.hn
  have hv (x) : (graph4 k q d e).1.1 x = 1 := (scalar4_eval _ _).trans (he x)
  have hu (x) : value (graph4 k q d e).2 x = 1 := by
    change value (jet4 n α (tilde k q d e)) x = 1
    rw [h.tilde_one he,jet4_eval,he]
  have hh := unit_derivative ha hv (fun _ => rfl) hu h.k_pos h.k_le h.alpha h.alpha'.le
    (h.graph4_deriv (at_one he) hd w) p
  rw [scalar4_eval] at hh
  exact hh

end PrescribedLp.Spherical
