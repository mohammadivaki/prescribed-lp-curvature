import PrescribedLp.HighResidual

/-! # The partial derivative of the higher residual at a solution -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient
variable {n k : ℕ} {α : ℝ≥0} {q : ℝ}
  {v g s : Ambient n → ℝ}
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 12
set_option maxRecDepth 1800

variable (E : HolderModel n 5 0 α ℝ) (F : HolderModel n 3 0 α ℝ)
variable {i : E.E →L[ℝ] C2 n α} {z : (F.E × F.E) × E.E}
  {R : (F.E × F.E) × E.E → F.E} {u : E.E} {d : F.E × F.E}

def HighSolves (k : ℕ) (q : ℝ) (d : F.E × F.E) (u : E.E) :=
  Positive (F.read d.1) ∧ Positive (F.read d.2) ∧
  Auxiliary k q (F.read d.1) (F.read d.2) (E.read u)

theorem high_matches (d : F.E × F.E) :
    Matches (F.inc d.1,F.inc d.2) (F.read d.1) (F.read d.2) :=
  ⟨fun p => (F.read_apply _ p).symm,fun p => (F.read_apply _ p).symm⟩

theorem HighSolves.low (h : HighSolves E F k q d u) (hi : ∀ w, value (i w) = E.inc w)
    (hn : 0 < n) (hk : k ≤ n) (hα' : α ≤ 1) :
    Solves k q (F.inc d.1,F.inc d.2) (i u) :=
  (high_matches F d).solves hn hk hα' h.1 h.2.1 h.2.2
    (fun p => E.match_lift (hi u).symm _ (point_ne p))

theorem high_of_low (h : Solves k q (F.inc d.1,F.inc d.2) (i u))
    (hi : ∀ w, value (i w) = E.inc w) (hn : 0 < n) (hk : k ≤ n) (hα' : α ≤ 1) :
    HighSolves E F k q d u := by
  obtain ⟨hv,hg⟩ := h.1.positive (high_matches F d)
  have he := h.auxiliary hn hk hα' (high_matches F d)
  have hr : Regular (E.read u) := regular_of_contDiffAt
    fun _ hx => (E.regular u _ hx).cont.of_le (by norm_num)
  exact ⟨hv,hg,he.replace_support hr fun x hx =>
    E.match_lift (hi u).symm _ (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))⟩

end PrescribedLp.Spherical

