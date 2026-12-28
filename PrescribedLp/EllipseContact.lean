import PrescribedLp.Projection

/-! # The midpoint and first contact in Lemma 2.1

The points (±d,0) belong to the interior of the projection for
d = R/(2√(n+1)). Keep the horizontal semiaxis d/2 fixed and
increase the vertical semiaxis from r/4 until first contact, as in
M. N. Ivaki, Existence and uniqueness of solutions to curvature
problems, Habilitationsschrift, TU Wien (2024), Lemma 1.2.1.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

set_option maxHeartbeats 580000

variable {f : ℝ → ℝ} {a b d r : ℝ}

theorem projection_convex (f : ℝ → ℝ) : Convex ℝ (projection f) := by
  intro x hx y hy u v hu hv huv t
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  calc
    _ = u * (x.1 * cos t + x.2 * sin t) + v * (y.1 * cos t + y.2 * sin t) := by ring
    _ ≤ u * f t + v * f t := add_le_add (mul_le_mul_of_nonneg_left (hx t) hu)
      (mul_le_mul_of_nonneg_left (hy t) hv)
    _ = f t := by rw [← add_mul,huv,one_mul]

theorem projection_origin (hr : 0 < r) (hm : ∀ t, r ≤ f t) :
    (0 : ℝ × ℝ) ∈ interior (projection f) := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r/2,by positivity,?_⟩)
  intro z hz t
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hz
  have hx : z.1 * cos t ≤ r/2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)).trans hz.1.le
  have hy : z.2 * sin t ≤ r/2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one t)).trans hz.2.le
  linarith only [hx,hy,hm t]

/-- The midpoint of (a,b) and (0,−b) belongs to P. The second point
belongs to the disk of radius r since |b| ≤ r. -/
theorem projection_midpoint (hm : ∀ t, r ≤ f t) (hab : (a,b) ∈ projection f)
    (hb : |b| ≤ r) : (a/2,0) ∈ projection f := by
  have hv : (0,-b) ∈ projection f := by
    intro t
    simp only [zero_mul,zero_add]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one t)).trans (hb.trans (hm t))
  have he : midpoint ℝ (a,b) (0,-b) = (a/2,0) := by
    rw [midpoint_eq_smul_add]
    ext <;> simp [invOf_eq_inv]
    ring
  exact he ▸ (projection_convex f).midpoint_mem hab hv

/-- The two horizontal points in Lemma 1.2.1 of the thesis, with d = R/(2√(n+1)). -/
theorem projection_axis (hr : 0 < r) (hm : ∀ t, r ≤ f t)
    (hs : ∀ t, f (t+π) = f t) (hab : (a,b) ∈ projection f)
    (hb : |b| ≤ r) (hd : 0 < d) (ha : d < a/2) :
    (d,0) ∈ interior (projection f) ∧ (-d,0) ∈ interior (projection f) := by
  have hm' := projection_midpoint hm hab hb
  have hneg : (-(a/2),0) ∈ projection f := by
    intro t
    simpa only [cos_add_pi,hs,zero_mul,add_zero,neg_mul,mul_neg] using hm' (t+π)
  let u := d/(a/2)
  have h₀ : 0 < a/2 := hd.trans ha
  have hu : 0 ≤ u := (div_pos hd h₀).le
  have hu' : 0 < 1-u := sub_pos.mpr ((div_lt_one h₀).mpr ha)
  have he : u*(a/2) = d := div_mul_cancel₀ _ h₀.ne'
  have hi {x : ℝ} (hx : (x,0) ∈ projection f) : (u*x,0) ∈ interior (projection f) := by
    have := (projection_convex f).combo_self_interior_mem_interior hx
      (projection_origin hr hm) hu hu' (by ring)
    simpa only [smul_zero,add_zero,Prod.smul_mk,smul_eq_mul,mul_zero] using this
  simpa only [mul_neg,he] using And.intro (hi hm') (hi hneg)

/-- The rectangle with half-sides d/2 and r/4 lies in the interior
of the convex hull of (±d,0) and the disk of radius r/2. Compare
their support functions in the direction (cos t,sin t). -/
theorem rectangle_in_hull (hr : 0 < r) (d t : ℝ) :
    d/2 * |cos t| + r/4 * |sin t| < max (d * |cos t|) (r/2) := by
  have hx := le_max_left (d * |cos t|) (r/2)
  have hy := le_max_right (d * |cos t|) (r/2)
  rcases (abs_sin_le_one t).eq_or_lt with hs | hs
  · have hc : |cos t| = 0 := by
      have he := congrArg (fun z : ℝ => z^2) hs
      simp only [sq_abs,one_pow] at he
      rw [abs_eq_zero]
      nlinarith only [he,cos_sq_add_sin_sq t]
    rw [hc,hs]
    rw [hc] at hy
    linarith only [hr,hy]
  · linarith only [hx,hy,mul_lt_mul_of_pos_left hs hr]

/-- The initial ellipse has semiaxes d/2 and r/4. -/
theorem initial_ellipse (hr : 0 < r) (hm : ∀ t, r ≤ f t) (hd : 0 < d)
    (haxis : (d,0) ∈ interior (projection f) ∧ (-d,0) ∈ interior (projection f)) :
    (∀ t, d * |cos t| ≤ f t) ∧
    ∀ t, r^2/16 + ((d/2)^2-r^2/16)*cos t^2 < f t^2 := by
  have hx (t : ℝ) : d * |cos t| ≤ f t := by
    rw [← abs_of_pos hd,← abs_mul,abs_le]
    have hp := interior_subset haxis.1 t
    have hn := interior_subset haxis.2 t
    simp only [zero_mul,add_zero,neg_mul] at hp hn
    exact ⟨neg_le.mp hn,hp⟩
  refine ⟨hx,fun t => ?_⟩
  have hrect := (rectangle_in_hull hr d t).trans_le
    (max_le (hx t) (show r/2 ≤ f t by linarith only [hr,hm t]))
  refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hrect (by positivity) (by decide : 2 ≠ 0))
  rw [add_sq,mul_pow (d/2),mul_pow (r/4),sq_abs,sq_abs]
  have hcross := mul_nonneg (mul_nonneg (by positivity : 0 ≤ d/2) (abs_nonneg (cos t)))
    (mul_nonneg (by positivity : 0 ≤ r/4) (abs_nonneg (sin t)))
  linarith only [hcross,congrArg (fun y => r^2*y) (cos_sq_add_sin_sq t)]

/-- Increase the square of the vertical semiaxis from r²/16 until the
ellipse first touches the projection. The vertical support is r. -/
theorem contact {A : ℝ} (hf : Continuous f) (hper : Function.Periodic f (2*π))
    (hr : 0 < r) (hvert : f (π/2) = r)
    (hinit : ∀ t : ℝ, r^2/16 + (A-r^2/16)*cos t^2 < f t^2) :
    ∃ B ∈ Icc (r^2/16) (r^2), ∃ t : ℝ, B + (A-B)*cos t^2 = f t^2 ∧
      ∀ u : ℝ, B + (A-B)*cos u^2 ≤ f u^2 := by
  let I := Icc (r^2/16) (r^2)
  let W := {b : ℝ | ∀ t : ℝ, b + (A-b)*cos t^2 ≤ f t^2}
  have hw : IsClosed W := by
    unfold W
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have hc : IsCompact (I ∩ W) := isCompact_Icc.inter_right hw
  have hi : r^2/16 ∈ I ∩ W := ⟨⟨le_rfl,by linarith only [sq_pos_of_pos hr]⟩,fun t => (hinit t).le⟩
  obtain ⟨B,hB,hmax⟩ := hc.exists_isMaxOn ⟨_,hi⟩ continuous_id.continuousOn
  let D (t : ℝ) := f t^2 - (B + (A-B)*cos t^2)
  have hd : Continuous D := by unfold D; fun_prop
  have hp : Function.Periodic D (2*π) := by
    intro t
    unfold D
    rw [hper t,cos_add_two_pi]
  obtain ⟨t,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr two_pi_pos.le) hd.continuousOn
  have hleast (u : ℝ) : D t ≤ D u := by
    obtain ⟨v,hv,he⟩ := hp.exists_mem_Ico₀ two_pi_pos u
    rw [he]
    exact hmin (Ico_subset_Icc_self hv)
  refine ⟨B,hB.1,t,le_antisymm (hB.2 t) ?_,hB.2⟩
  by_contra! hbad
  have hpos : 0 < D t := sub_pos.mpr hbad
  have hlt : B < B + D t := lt_add_of_pos_right _ hpos
  apply (not_le.mpr hlt)
  apply hmax (a:=B + D t)
  refine ⟨⟨hB.1.1.trans hlt.le,?_⟩,fun u => ?_⟩
  · have hv : D (π/2) = r^2 - B := by simp [D,hvert]
    have h := (hleast (π/2)).trans_eq hv
    linarith
  · have h : D t ≤ f u^2 - (B + (A-B)*cos u^2) := hleast u
    linarith only [h,mul_nonneg hpos.le (sq_nonneg (cos u))]

end PrescribedLp.ChouWang
