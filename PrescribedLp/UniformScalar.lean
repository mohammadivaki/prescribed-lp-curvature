import PrescribedLp.UniformBounds
import PrescribedLp.UniformInputs

/-! # The norm of the data after the change of normalization in §3 -/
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

theorem SphereBound.ray (h : SphereBound 2 f M) : Ray f := by
  refine ⟨fun a ha x => ?_,h.smooth⟩
  by_cases hx : x = 0
  · simp [hx]
  simpa only [pow_zero,one_smul] using h.scale a ha x hx

theorem SphereBound.same (h : SphereBound r f M) {x : Ambient n} (hx : x ≠ 0) :
    f x = f (point x hx) := by
  simpa only [point_mul,pow_zero,one_smul] using h.scale _ (norm_pos_iff.mpr hx) _
    (point_ne (point x hx))

theorem SphereBound.bundle_eq (h : ∀ j, SphereBound r (S j) M)
    {x : Ambient n} (hx : x ≠ 0) (j : ℕ) : bundle S x (idx j) = S j x := by
  apply pack_apply (M:=M)
  intro i
  rw [Real.norm_eq_abs,(h i).same hx]
  exact (h i).val (norm_sphere_point _)

theorem SphereBound.component (h : ∀ j, SphereBound r (S j) M) (j : ℕ) :
    SphereBound r (slice (bundle S) (idx j)) M := by
  have he (x : Ambient n) (hx : x ≠ 0) : slice (bundle S) (idx j) =ᶠ[𝓝 x] S j :=
    (eventually_ne_nhds hx).mono fun _ hy => bundle_eq h hy j
  refine ⟨fun a ha x hx => ?_,fun y hy => ((h j).smooth _ hy).congr_of_eventuallyEq
    (he y hy),fun i hi x hx => ?_⟩
  · rw [(he _ (smul_ne_zero ha.ne' hx)).eq_of_nhds,(he _ hx).eq_of_nhds,(h j).scale _ ha _ hx]
  · rw [((he _ (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).iteratedFDeriv ℝ i).eq_of_nhds]
    exact (h j).bound i hi x hx

theorem SphereBound.component_field (h : ∀ j, SphereBound 2 (S j) M)
    (hl : ∀ j x, ‖x‖ = 1 → a ≤ S j x) (j : ℕ) :
    Field (slice (bundle S) (idx j)) a (2*M) := by
  apply (component h j).field
  intro x hx
  rw [slice,bundle_eq h (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))]
  exact hl j x hx

theorem SphereBound.family_class (h : ∀ j, SphereBound (m+1) (S j) M) :
    ClassOn m 1 (bundle S) := fun _ hx => (SphereBound.near hx h).regular

def root (n k : ℕ) (u : ℝ) := ((n.choose k:ℝ) * u) ^ (k:ℝ)⁻¹

theorem root_smooth {l : WithTop ℕ∞} (hk : k ≤ n) (ha : 0 < a) :
    ContDiffAt ℝ l (root n k) a :=
  (contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne (mul_pos (choose_pos hk) ha).ne'

theorem root_pos (hk : k ≤ n) (ha : 0 < a) : 0 < root n k a :=
  Real.rpow_pos_of_pos (mul_pos (choose_pos hk) ha) _

theorem root_mono (hk : k ≤ n) (ha : 0 < a) (hab : a ≤ b) : root n k a ≤ root n k b :=
  Real.rpow_le_rpow (mul_pos (choose_pos hk) ha).le
    (mul_le_mul_of_nonneg_left hab (choose_pos hk).le) (by positivity)

theorem root_bound (hk : k ≤ n) (ha : 0 < a) (hM : 0 < M) :
    ∃ B, 0 < B ∧ ∀ f : Ambient n → ℝ, SphereBound 2 f M →
      (∀ x, ‖x‖ = 1 → a ≤ f x) → SphereBound 2 (rootDatum k f) B := by
  obtain ⟨B,hB,hJ⟩ := JetBound.on_compact isCompact_Icc
    (K:=Icc a M) (φ:=root n k) (fun _ hx => root_smooth hk (ha.trans_le hx.1))
  refine ⟨max (root n k M) (B*M+B*M*M),(root_pos hk hM).trans_le (le_max_left _ _),
    fun f hf hl => ?_⟩
  have hp (x : Ambient n) (hx : x ≠ 0) : 0 < f x := by
    rw [hf.same hx]
    exact ha.trans_le (hl _ (norm_sphere_point _))
  have hr : Ray (rootDatum k f) :=
    ⟨fun c hc x => by simp only [rootDatum,hf.ray.scale c hc],
      fun x hx => (root_smooth hk (hp _ hx)).comp (f:=f) x (hf.smooth _ hx)⟩
  apply bound_of_jet hr
  · intro x hx
    have hc := ha.trans_le (hl x hx)
    change |root n k (f x)| ≤ _
    rw [abs_of_pos (root_pos hk hc)]
    exact (root_mono hk hc ((le_abs_self _).trans (hf.val hx))).trans (le_max_left _ _)
  · intro x hx
    exact ((hJ _ ⟨hl x hx,(le_abs_self _).trans (hf.val hx)⟩).comp (f:=f) (hf.jet hx)).mono
      (le_max_right _ _)

end PrescribedLp.Uniform
