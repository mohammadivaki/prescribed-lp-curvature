import PrescribedLp.Admissible

/-! # The auxiliary equation as a smooth map between Banach spaces -/

open Filter Metric Topology Set TauCeti Finset InnerProductSpace
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n k : ℕ} {α : ℝ≥0} {p : RoundSphere n} {u : C2 n α} {d : ℝ}

variable {a : Pair n α} {b : Input n α} {q : ℝ}
  {r : Fin n → ℝ} {e : OrthonormalBasis (Fin n) ℝ (tang p.val)}

variable {v g : Ambient n → ℝ}

def normal (n : ℕ) (hα : α ≤ 1) : H n α (Ambient n) :=
  (scalar_lift (n:=n) (u:=id) hα (fun _ _ => contDiffAt_id)).choose

@[simp] theorem normal_apply (hα : α ≤ 1) (p : RoundSphere n) : normal n hα p = p.val :=
  (scalar_lift (n:=n) (u:=id) hα (fun _ _ => contDiffAt_id)).choose_spec p

def blocks (hα : α ≤ 1) (b : Input n α) : H n α (Block n) :=
  HolderSpace.prodMkL (normal n hα,HolderSpace.prodMkL (hessian b.2,b.1.1))

@[simp] theorem blocks_apply (hα : α ≤ 1) (p : RoundSphere n) (b : Input n α) :
    blocks hα b p = block b.2 p (b.1.1 p) := by simp [blocks,block]

theorem blocks_smooth (hα : α ≤ 1) : ContDiff ℝ ∞ (blocks (n:=n) hα) :=
  HolderSpace.prodMkL.contDiff.comp (contDiff_const.prodMk
    (HolderSpace.prodMkL.contDiff.comp ((hessian.contDiff.comp contDiff_snd).prodMk
      (contDiff_fst.comp contDiff_fst))))

abbrev Scalars := ℝ × ℝ × ℝ

def scalars (b : Input n α) : H n α Scalars :=
  HolderSpace.prodMkL (value b.2,HolderSpace.prodMkL b.1)

@[simp] theorem scalars_apply (p : RoundSphere n) (b : Input n α) :
    scalars b p = (value b.2 p,b.1.1 p,b.1.2 p) := by simp [scalars]

theorem scalars_smooth (n : ℕ) (α : ℝ≥0) : ContDiff ℝ ∞ (scalars (n:=n) (α:=α)) :=
  HolderSpace.prodMkL.contDiff.comp ((value.contDiff.comp contDiff_snd).prodMk
    (HolderSpace.prodMkL.contDiff.comp contDiff_fst))

def power (q : ℝ) (z : Scalars) := z.1 ^ q * z.2.2 / z.2.1

theorem Admissible.power_smooth (h : Admissible b) (q : ℝ) (p : RoundSphere n) :
    SmoothNear (power q) (scalars b p) := by
  rw [scalars_apply]
  have hs : ∀ᶠ z : Scalars in 𝓝 (value b.2 p,b.1.1 p,b.1.2 p), 0 < z.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (h.support p))
  have hv : ∀ᶠ z : Scalars in 𝓝 (value b.2 p,b.1.1 p,b.1.2 p), 0 < z.2.1 :=
    continuous_snd.fst.continuousAt.eventually (lt_mem_nhds (h.data p).1)
  unfold SmoothNear
  filter_upwards [hs,hv] with z hz hv'
  exact ((contDiffAt_fst.rpow_const_of_ne hz.ne').mul
    (contDiffAt_snd.comp _ contDiffAt_snd)).div (contDiffAt_fst.comp _ contDiffAt_snd) hv'.ne'

theorem Admissible.speed_smooth (h : Admissible b) (hk : k ≤ n) (hα : α ≤ 1)
    (p : RoundSphere n) : SmoothNear (speedAt k) (blocks hα b p) := by
  rw [blocks_apply]
  obtain ⟨r,e,hp⟩ := principal_exists b.2 p (b.1.1 p)
  have he (j : ℕ) (hj : j ≤ n) : ∀ᶠ z in 𝓝 (block b.2 p (b.1.1 p)), 0 < sigma j z :=
    (sigma_smooth n j).continuous.continuousAt.eventually
      (lt_mem_nhds (by rw [hp.sigma j hj]; exact elem_pos hj (h.eigen_pos hp)))
  exact ((he (n-k) (Nat.sub_le n k)).and (he n le_rfl)).mono fun _ hz =>
    speedAt_smooth hk hz.1 hz.2

def residual (k : ℕ) (q : ℝ) (hα : α ≤ 1) (b : Input n α) : H n α ℝ :=
  compose (power q) (scalars b) - compose (speedAt k) (blocks hα b)

theorem Admissible.smooth (h : Admissible b) (hk : k ≤ n) (q : ℝ) (hα : α ≤ 1) :
    ContDiffAt ℝ ∞ (residual k q hα) b :=
  ((compose_local (h.power_smooth q)).1.comp b (scalars_smooth _ _).contDiffAt).sub
    ((compose_local (h.speed_smooth hk hα)).1.comp b (blocks_smooth hα).contDiffAt)

theorem Admissible.residual_apply (h : Admissible b) (hk : k ≤ n) (q : ℝ) (hα : α ≤ 1)
    (p : RoundSphere n) :
    residual k q hα b p = value b.2 p ^ q * b.1.2 p / b.1.1 p -
      speedAt k (block b.2 p (b.1.1 p)) := by
  change compose (power q) (scalars b) p - compose (speedAt k) (blocks hα b) p = _
  rw [(compose_local (h.power_smooth q)).2,(compose_local (h.speed_smooth hk hα)).2,
    scalars_apply,blocks_apply]
  rfl


theorem lift_regular (u : C2 n α) : Regular (lift u) :=
  regular_of_contDiffAt fun _ hx => lift_reg u (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))

theorem Principal.radii (h : Principal u p (a.1 p) r e) (hv : ∀ p : RoundSphere n, a.1 p = v p) :
    HasRadii p (radiiForm (lift u) v p) r :=
  h.has.congr fun y _ _ => by rw [radii_lift,hv]

theorem Admissible.iff_zero (h : Admissible (a,u)) (hk : k ≤ n) (hα : α ≤ 1)
    (hv : ∀ p : RoundSphere n, a.1 p = v p) (hg : ∀ p : RoundSphere n, a.2 p = g p) :
    Auxiliary k q v g (lift u) ↔ residual k q hα (a,u) = 0 := by
  constructor
  · intro hs
    ext p
    obtain ⟨r,e,hp⟩ := principal_exists u p (a.1 p)
    obtain ⟨r',hr',hpos,he⟩ := hs.2.2 _ (norm_sphere_point p)
    have hrr := (hp.radii hv).unique hr'
    subst r'
    rw [h.residual_apply hk q hα]
    dsimp only
    rw [hp.speed_eq hk hpos,hv,hg,he,lift_coe,sub_self]
    rfl
  · intro he
    have hu (p : RoundSphere n) : 0 < lift u p := by rw [lift_coe]; exact h.support p
    refine ⟨lift_regular u,fun x hx => hu ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩,?_⟩
    intro x hx
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    obtain ⟨r,e,hp⟩ := principal_exists u p (a.1 p)
    have hpos := h.eigen_pos hp
    refine ⟨r,hp.radii hv,hpos,?_⟩
    have hz := h.residual_apply hk q hα p
    rw [he] at hz
    dsimp only at hz
    rw [hp.speed_eq hk hpos,hv,hg] at hz
    change speed k r = lift u p ^ q * g p / v p
    rw [lift_coe]
    exact (sub_eq_zero.mp hz.symm).symm

end PrescribedLp.Spherical
