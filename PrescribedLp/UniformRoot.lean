import PrescribedLp.UniformScalar
import PrescribedLp.UniformLimit

/-! # The Hölder class of the normalized data in a family -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}
open EK Trace
open scoped RealInnerProductSpace
variable {f s : Ambient n → ℝ} {a b A : ℝ} {r : ℕ}
variable {F : ℕ → Ambient n → ℝ} {p : ℝ} {ℓ : ℕ}

structure Datum (r : ℕ) (f : Ambient n → ℝ) (a M : ℝ) : Prop extends SphereBound r f M where
  lower_bound : ∀ x, ‖x‖ = 1 → a ≤ f x

theorem Datum.positive (h : Datum r f a M) (ha : 0 < a) : Positive f :=
  fun _ hx => ha.trans_le (h.lower_bound _ hx)

theorem Datum.lower (h : Datum r f a M) (hm : m ≤ r) : Datum m f a M :=
  ⟨h.toSphereBound.lower hm,h.lower_bound⟩

theorem Datum.field (h : Datum 2 f a M) : Field f a (2*M) :=
  h.toSphereBound.field h.lower_bound

theorem Datum.component (h : ∀ j, Datum 2 (F j) a M) (j : ℕ) :
    Field (slice (bundle F) (idx j)) a (2*M) :=
  SphereBound.component_field (fun j => (h j).toSphereBound) (fun j => (h j).lower_bound) j

theorem Datum.root (hk : k ≤ n) (ha : 0 < a) (hM : 0 < M) (h : ∀ j, Datum 2 (F j) a M) :
    ∃ B, 0 < B ∧ ∀ j, Datum 2 (rootDatum k (F j)) (Uniform.root n k a) B := by
  obtain ⟨B,hB,hb⟩ := root_bound hk ha hM
  refine ⟨B,hB,fun j => ⟨hb _ (h j).toSphereBound (h j).lower_bound,fun x hx => ?_⟩⟩
  exact root_mono hk ha ((h j).lower_bound x hx)

def roots (k : ℕ) (F : ℕ → Ambient n → ℝ) (j : ℕ) := rootDatum k (F j)

theorem root_class (hk : k ≤ n) (ha : 0 < a) (hM : 0 < M)
    (h : ∀ j, Datum (m+1) (F j) a M) (hm : 1 ≤ m) : ClassOn m 1 (bundle (roots k F)) := by
  have hh (j) := (h j).lower (show 2 ≤ m+1 by omega)
  have hc := SphereBound.family_class (fun i => (h i).toSphereBound)
  have hp := positive_all ha (Datum.component hh)
  obtain ⟨B,_,hB⟩ := Datum.root hk ha hM hh
  intro x hx
  have hd : ∀ t, ContDiffAt ℝ (↑(m+1:ℕ)) (root n k) (bundle F x t) :=
    fun t => root_smooth hk (hp t x hx)
  obtain ⟨he,hnear⟩ := apply_smooth hd
  rw [Nat.cast_add,Nat.cast_one] at he
  apply (HolderRegularAt.smooth_comp zero_lt_one le_rfl he (hc x hx)).congr
  filter_upwards [(hc x hx).cont.continuousAt.eventually hnear,
    eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy hn
  apply ContinuousMap.ext
  intro t
  refine denseRange_stoneCechUnit.induction_on (p:=fun z => bundle (roots k F) y z =
    apply (root n k) (bundle F y) z) t
    (isClosed_eq (bundle (roots k F) y).continuous (apply _ _).continuous) (fun j => ?_)
  rw [hy,SphereBound.bundle_eq (fun i => (hh i).toSphereBound) hn]
  exact SphereBound.bundle_eq (S:=roots k F) (fun i => (hB i).toSphereBound) hn j

end PrescribedLp.Uniform
