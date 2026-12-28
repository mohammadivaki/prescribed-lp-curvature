import PrescribedLp.Implicit
import PrescribedLp.MovingSphere
import PrescribedLp.Covariance

/-! # The solution as a function of the orthogonal transformation -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {a : Pair n α} {q : ℝ} {u w : C2 n α} {v g : Ambient n → ℝ}


def ClassOn (m : ℕ) (β : ℝ) (f : Ambient n → Y) : Prop :=
  ∀ x, ‖x‖ = 1 → HolderRegularAt m β f x

theorem ClassOn.of_smooth {β : ℝ} (hβ : β ≤ 1)
    (h : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ (m+1) f x) : ClassOn m β f :=
  fun x hx => HolderRegularAt.of_contDiff hβ (h x hx)

def moved (hα : α ≤ 1) (v g : Ambient n → ℝ) (R : Endom n) : Pair n α :=
  (pull hα v R,pull hα g R)

theorem moved_apply (hα : α ≤ 1) (hαβ : α < β) (hβ : β ≤ 1)
    (hv : ClassOn m β v) (hg : ClassOn m β g) :
    ∀ᶠ R : Endom n in 𝓝 1, Matches (moved hα v g R) (v ∘ R) (g ∘ R) := by
  filter_upwards [pull_near hα hαβ (holder_zero_of_higher hβ hv),
    pull_near hα hαβ (holder_zero_of_higher hβ hg)] with R hv' hg'
  exact ⟨hv',hg'⟩

theorem Matches.moved_one (ha : Matches a v g) (hα : α ≤ 1)
    (hαβ : α < β) (hβ : β ≤ 1) (hv : ClassOn m β v) (hg : ClassOn m β g) :
    moved hα v g 1 = a := by
  have he := (moved_apply hα hαβ hβ hv hg).self_of_nhds
  apply Prod.ext
  · ext p
    exact (he.shift p).trans (ha.shift p).symm
  · ext p
    exact (he.datum p).trans (ha.datum p).symm

theorem moved_holder (hα : α ≤ 1) (hαβ : α < β) (hβ : β ≤ 1)
    (hv : ClassOn m β v) (hg : ClassOn m β g) :
    HolderRegularAt m ((β:ℝ)-α) (moved hα v g) 1 :=
  (pull_holder hα hαβ hβ hv).prod (pull_holder hα hαβ hβ hg)

def orbit (k : ℕ) (q : ℝ) (hα : α ≤ 1) (v g : Ambient n → ℝ) : Endom n → C2 n α :=
  solve k q ∘ moved hα v g

theorem Solves.orbit_holder (h : Solves k q a u) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) (ha : Matches a v g)
    (hv : ClassOn m β v) (hg : ClassOn m β g) :
    HolderRegularAt m ((β:ℝ)-α) (orbit k q (hαβ.le.trans hβ) v g) 1 ∧
    ∀ᶠ R : Endom n in 𝓝 1,
      Auxiliary k q (v ∘ R) (g ∘ R) (lift (orbit k q (hαβ.le.trans hβ) v g R)) := by
  have hl := hαβ.trans_le hβ
  have he := ha.moved_one hl.le hαβ hβ hv hg
  have hm := moved_holder hl.le hαβ hβ hv hg
  obtain ⟨hd,hs⟩ := h.implicit hk0 hk hq hα hl
  have hp : 0 < (β:ℝ)-α := sub_pos.mpr (NNReal.coe_lt_coe.mpr hαβ)
  have hp' : (β:ℝ)-α ≤ 1 := (sub_le_self _ α.2).trans (NNReal.coe_le_coe.mpr hβ)
  rw [← he] at hd hs
  refine ⟨HolderRegularAt.smooth_comp hp hp' (hd.of_le (by exact_mod_cast
    (show (m:ℕ∞)+1 ≤ ⊤ from le_top))) hm,?_⟩
  filter_upwards [hm.cont.continuousAt.eventually hs,moved_apply hl.le hαβ hβ hv hg]
    with R hR hR'
  exact hR.auxiliary (hk0.trans_le hk) hk hl.le hR'

end PrescribedLp.Spherical
