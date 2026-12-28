import PrescribedLp.GradientEstimate
import PrescribedLp.TraceRadii
import PrescribedLp.Height
import Mathlib.Analysis.Convex.Strict

/-!
# The inverse Gauss map and the convex body of §2

We intersect the closed half-spaces given by the support function. Along a
great circle ending at y, positivity of the principal radii implies that
the scalar product of the inverse Gauss map with y is strictly increasing.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient
open ChouWang

variable {n k : ℕ} {x y z v : Ambient n} {s f : Ambient n → ℝ} {p : ℝ}

/-- The inverse Gauss map, represented in ambient coordinates. -/
def X (s : Ambient n → ℝ) := gradient (extend s)

/-- The closed convex body determined by the support inequalities. -/
def body (s : Ambient n → ℝ) : Set (Ambient n) :=
  {z | ∀ x, ‖x‖ = 1 → ⟪z,x⟫ ≤ s x}

theorem X_eq (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x) :
    X s x = s x • x + sphericalGradient s x := by
  rw [← extend_tangential hx hs,tangential,extend_eq _ hx]
  exact (add_sub_cancel _ _).symm

theorem X_support (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x) : ⟪X s x,x⟫ = s x :=
  (radial (extend_homogeneous _) (extend_regular hx hs)).trans (extend_eq _ hx)

theorem X_regular {m : WithTop ℕ∞} (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ (m + 1) s x) :
    ContDiffAt ℝ m (X s) x := by
  let L : (Ambient n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Ambient n :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm
  exact L.contDiff.contDiffAt.comp x ((extend_regular hx hs).fderiv_right le_rfl)

theorem X_regular_two (hx : ‖x‖ = 1) (hs : ContDiffAt ℝ 3 s x) :
    ContDiffAt ℝ 2 (X s) x := grad_reg (extend_regular hx hs)

theorem X_positive (hn : 0 < n) (hp : Prescribed k p f s) (hx : ‖x‖ = 1)
    (hs : ContDiffAt ℝ 3 s x) (hv : ‖v‖ = 1) (ho : ⟪x,v⟫ = 0) :
    0 < ⟪fderiv ℝ (X s) x v,v⟫ := by
  obtain ⟨r,hR,hr,_⟩ := (extend_prescribed hp).2.2.2 x hx
  have hh := (hr _).trans_le (hR.first_le hn hx hv ho)
  rwa [radiiForm_eq (extend_homogeneous _) (extend_regular hx hs)] at hh

theorem velocity_shift (x v : Ambient n) (t : ℝ) :
    velocity x v t = arc x v (t + Real.pi / 2) := by
  simp [velocity,arc,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]

private theorem X_arc_deriv (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z)
    (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪x,v⟫ = 0) (a t : ℝ) :
    HasDerivAt (fun b => ⟪X s (arc x v b),arc x v a⟫)
      (Real.sin (a-t) * ⟪fderiv ℝ (X s) (arc x v t) (velocity x v t),velocity x v t⟫) t := by
  have ht := norm_arc hx hv ho t
  have h := (X_regular_two ht (hs _ ht)).differentiableAt (by simp)
  have he : arc x v a = Real.cos (a-t) • arc x v t + Real.sin (a-t) • velocity x v t := by
    change arc x v a = arc (arc x v t) (velocity x v t) (a-t)
    rw [velocity_shift,arc_shift,sub_add_cancel]
  have hw : ⟪fderiv ℝ (X s) (arc x v t) (velocity x v t),arc x v t⟫ = 0 :=
    radial_pair (extend_homogeneous _) (extend_regular ht (hs _ ht)) _
  apply ((h.hasFDerivAt.comp_hasDerivAt t (arc_deriv x v t)).inner ℝ
    (hasDerivAt_const t (arc x v a))).congr_deriv
  simp only [inner_zero_right,zero_add,he,inner_add_right,real_inner_smul_right,hw,mul_zero]

/-- Positive curvature implies a strict support inequality away from the contact normal. -/
theorem X_strict (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : y ≠ x) : ⟪X s x,y⟫ < s y := by
  by_cases hop : y = -x
  · subst y
    rw [inner_neg_right,X_support hx (hs _ hx)]
    exact (neg_neg_of_pos (hp.2.1 _ hx)).trans (hp.2.1 _ hy)
  obtain ⟨v,hv,ho,he⟩ := exists_arc_to hx hy (unit_tangent_of_ne hx hy hne hop)
  let a := Real.arccos ⟪x,y⟫
  change arc x v a = y at he
  have ha : 0 < a := by
    refine lt_of_le_of_ne (Real.arccos_nonneg _) ?_
    intro h
    rw [← h,arc_zero] at he
    exact hne he.symm
  have hπ := Real.arccos_le_pi ⟪x,y⟫
  change a ≤ Real.pi at hπ
  have hm : StrictMonoOn (fun t => ⟪X s (arc x v t),arc x v a⟫) (Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a)
      (fun t _ => (X_arc_deriv hs hx hv ho a t).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    rintro t ⟨ht,hta⟩
    rw [(X_arc_deriv hs hx hv ho a t).deriv, velocity_shift]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hta) (by linarith))
      (X_positive hn hp (norm_arc hx hv ho t) (hs _ (norm_arc hx hv ho t))
        (norm_arc hx hv ho _) (inner_arc_velocity hx hv ho t))
  have hi := hm (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
  dsimp only at hi
  rwa [arc_zero,he,X_support hy (hs _ hy)] at hi

theorem X_mem (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) :
    X s x ∈ body s := by
  intro y hy
  by_cases h : y = x
  · subst y
    exact (X_support hx (hs _ hx)).le
  exact (X_strict hn hp hs hx hy h).le

theorem X_injective (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : X s x = X s y) : x = y := by
  by_contra hne
  have hh := X_strict hn hp hs hy hx hne
  rw [← he,X_support hx (hs _ hx)] at hh
  exact lt_irrefl _ hh

/-- Differentiating a supporting inequality in all tangent directions
determines the contact point uniquely. -/
theorem eq_X_of_support (hz : z ∈ body s) (hx : ‖x‖ = 1)
    (hs : ContDiffAt ℝ 3 s x) (he : ⟪z,x⟫ = s x) : z = X s x := by
  by_contra hne
  let v := z - X s x
  have hn : v ≠ 0 := sub_ne_zero.mpr hne
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hn
  have ho : ⟪x,w⟫ = 0 := by
    rw [real_inner_comm,show w = ‖v‖⁻¹ • (z - X s x) from rfl,real_inner_smul_left,
      inner_sub_left,X_support hx hs,he,sub_self,mul_zero]
  have hm : IsLocalMax (fun t => ⟪z,arc x w t⟫ - extend s (arc x w t)) 0 := by
    apply Eventually.of_forall
    intro t
    have hu := norm_arc hx hw ho t
    simpa only [extend_eq _ hu,arc_zero,extend_eq _ hx,he,sub_self] using
      (sub_nonpos.mpr (hz _ hu) : ⟪z,arc x w t⟫ - s (arc x w t) ≤ 0)
  have hd := hm.hasDerivAt_eq_zero (((hasDerivAt_const (0:ℝ) z).inner ℝ
    (arc_deriv x w 0)).sub (along_arc ((extend_regular hx hs).differentiableAt (by simp)) w))
  have hz' : ⟪v,w⟫ = 0 := by
    simp only [inner_zero_left,add_zero,velocity_zero] at hd
    rw [show v = z - X s x from rfl,inner_sub_left,X,inner_gradient_left]
    exact hd
  rw [show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_right] at hz'
  exact hn ((inner_self_eq_zero (𝕜 := ℝ)).mp
    ((mul_eq_zero.mp hz').resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))))

theorem body_closed (s : Ambient n → ℝ) : IsClosed (body s) := by
  have h : body s = ⋂ x : Ambient n, ⋂ _ : ‖x‖ = 1, {z | ⟪z,x⟫ ≤ s x} := by
    ext z
    simp [body]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem body_symmetric (hs : SymmetricData s) (hz : z ∈ body s) : -z ∈ body s := by
  intro x hx
  simpa only [inner_neg_right,inner_neg_left,hs x hx] using hz (-x) (by rwa [norm_neg])

theorem body_compact (hp : Prescribed k p f s) : IsCompact (body s) := by
  obtain ⟨x,hx,hmax⟩ := sphere_max hp.1.1
  refine (isCompact_closedBall (0 : Ambient n) (s x)).of_isClosed_subset (body_closed s) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hn : z = 0
  · rw [hn,norm_zero]
    exact (hp.2.1 _ hx).le
  have hw : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hn
  have hh := (hz _ hw).trans (hmax _ hw)
  rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr hn)] at hh

theorem interior_iff (hs : Regular s) :
    z ∈ interior (body s) ↔ ∀ x, ‖x‖ = 1 → ⟪z,x⟫ < s x := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε,hε,he⟩ x hx
    have hh : z + (ε/2) • x ∈ Metric.ball z ε := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hx,mul_one,
        abs_of_pos (half_pos hε)]
      linarith
    have hb := he hh x hx
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hx] at hb
    linarith
  intro h
  obtain ⟨u,hu,hmin⟩ := sphere_min (f := fun x => s x - ⟪z,x⟫) fun x hx =>
    (hs.1 _ hx).sub (continuousAt_const.inner continuousAt_id)
  refine ⟨s u - ⟪z,u⟫,sub_pos.mpr (h u hu),?_⟩
  intro y hy x hx
  rw [Metric.mem_ball,dist_eq_norm] at hy
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm (y-z) x)
  rw [inner_sub_left,hx,mul_one] at hi
  linarith only [hi,hy,hmin x hx]

theorem zero_mem_interior (hp : Prescribed k p f s) :
    (0 : Ambient n) ∈ interior (body s) := by
  rw [interior_iff hp.1]
  intro x hx
  rw [inner_zero_left]
  exact hp.2.1 _ hx

theorem body_strictConvex (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) : StrictConvex ℝ (body s) := by
  intro y hy z hz hne a b ha hb he
  rw [interior_iff hp.1]
  intro x hx
  have hl : a * ⟪y,x⟫ + b * ⟪z,x⟫ < a * s x + b * s x := by
    rcases (hy x hx).lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left (hz x hx) hb.le)
    have h' : ⟪z,x⟫ < s x := (hz x hx).lt_of_ne fun h' => hne
      ((eq_X_of_support hy hx (hs _ hx) h).trans (eq_X_of_support hz hx (hs _ hx) h').symm)
    exact add_lt_add_of_le_of_lt (by rw [h]) (mul_lt_mul_of_pos_left h' hb)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rwa [← add_mul,he,one_mul] at hl

/-- The inverse Gauss map parametrizes the entire boundary. -/
theorem frontier_iff (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) :
    z ∈ frontier (body s) ↔ ∃ x, ‖x‖ = 1 ∧ z = X s x := by
  rw [(body_closed _).frontier_eq,Set.mem_sdiff,interior_iff hp.1]
  constructor
  · rintro ⟨hz,he⟩
    push Not at he
    obtain ⟨x,hx,he⟩ := he
    exact ⟨x,hx,eq_X_of_support hz hx (hs _ hx) ((hz _ hx).antisymm he)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨X_mem hn hp hs hx,fun h => (h _ hx).ne (X_support hx (hs _ hx))⟩

/-- A unit outward normal to K at the boundary point z. -/
def OuterNormal (K : Set (Ambient n)) (z x : Ambient n) : Prop :=
  ‖x‖ = 1 ∧ ∀ y ∈ K, ⟪y,x⟫ ≤ ⟪z,x⟫

theorem normal_X (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) :
    OuterNormal (body s) (X s x) y ↔ y = x := by
  constructor
  · rintro ⟨hy,h⟩
    have hh := h _ (X_mem hn hp hs hy)
    rw [X_support hy (hs _ hy)] at hh
    by_contra hne
    exact (X_strict hn hp hs hx hy hne).not_ge hh
  rintro rfl
  exact ⟨hx,fun _ hz => (hz _ hx).trans_eq (X_support hx (hs _ hx)).symm⟩

theorem unique_normal (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hz : z ∈ frontier (body s)) :
    ∃! x, OuterNormal (body s) z x := by
  obtain ⟨x,hx,rfl⟩ := (frontier_iff hn hp hs).mp hz
  exact ⟨x, (normal_X hn hp hs hx).mpr rfl,fun _ h => (normal_X hn hp hs hx).mp h⟩

theorem X_neg (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) :
    X s (-x) = -X s x := by
  have hn' : ‖-x‖ = 1 := by rwa [norm_neg]
  symm
  apply eq_X_of_support (body_symmetric hp.2.2.1 (X_mem hn hp hs hx)) hn' (hs _ hn')
  rw [inner_neg_neg, X_support hx (hs _ hx), hp.2.2.1 _ hx]

theorem support_value (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) (hx : ‖x‖ = 1) :
    IsGreatest ((fun z => ⟪z,x⟫) '' body s) (s x) := by
  refine ⟨⟨X s x, X_mem hn hp hs hx, X_support hx (hs _ hx)⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hz _ hx

abbrev unitSphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1

theorem unit_norm (x : unitSphere n) : ‖(x : Ambient n)‖ = 1 := by
  simp [unitSphere]

def param (s : Ambient n → ℝ) (x : unitSphere n) := X s x

theorem param_closedEmbedding (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) : IsClosedEmbedding (param s) := by
  apply Continuous.isClosedEmbedding
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (X_regular_two (unit_norm x) (hs _ (unit_norm x))).continuousAt.comp
      continuous_subtypeVal.continuousAt
  · exact fun a b he => Subtype.ext (X_injective hn hp hs (unit_norm a) (unit_norm b) he)

theorem param_range (hn : 0 < n) (hp : Prescribed k p f s)
    (hs : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 3 s z) : range (param s) = frontier (body s) := by
  ext z
  rw [frontier_iff hn hp hs]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,unit_norm x,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,by simpa [unitSphere]⟩,rfl⟩

end PrescribedLp.Gradient

