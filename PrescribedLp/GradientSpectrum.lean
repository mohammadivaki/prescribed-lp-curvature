import PrescribedLp.GradientGeometry
import PrescribedLp.Sphere

open Filter Topology Module
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient
variable {n : ℕ} {x : Ambient n} {s : Ambient n → ℝ}

/-- The diagonalization used to define the principal radii realizes the
Rayleigh quotient characterization of the paper's support equation. -/
theorem rayleigh {Q : Ambient n → ℝ} (hx : ‖x‖ = 1)
    (e : OrthonormalBasis (Fin n) ℝ (tang x)) {r : Fin n → ℝ}
    (hr : Monotone r)
    (hq : ∀ v : tang x, ‖v‖ = 1 → Q v = ∑ i, r i * ⟪e i,v⟫ ^ 2) :
    HasRadii x Q r := by
  have one (u : tang x) (hu : ‖u‖ = 1) : ∑ j, ⟪e j,u⟫ ^ 2 = 1 := by
    calc
      _ = ∑ j, ⟪u,e j⟫ * ⟪e j,u⟫ := Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm (e j) u,sq]
      _ = _ := by rw [e.sum_inner_mul_inner,real_inner_self_eq_norm_sq,hu,one_pow]
  intro i
  constructor
  · let A : tang x →ₗ[ℝ] (Set.Iio i → ℝ) :=
      LinearMap.pi fun j => innerₗ (tang x) (e j.val)
    let L := A.ker.map (tang x).subtype
    have hl : L ≤ tang x := by
      rintro u ⟨v, _, rfl⟩
      exact v.property
    have hrank := A.finrank_range_add_finrank_ker
    have bound := A.range.finrank_le
    rw [finrank_pi,Fintype.card_Iio,Fin.card_Iio] at bound
    rw [tang_dim hx] at hrank
    have hk : n - i.val ≤ finrank ℝ L := by
      have he := (Submodule.equivMapOfInjective _ (tang x).subtype_injective A.ker).finrank_eq
      unfold L
      omega
    refine ⟨L,hl,hk,?_⟩
    rintro u ⟨v, hv, rfl⟩ hnorm
    change ‖v‖ = 1 at hnorm
    change r i ≤ Q (v : Ambient n)
    rw [hq v hnorm]
    calc
      _ = ∑ j, r i * ⟪e j,v⟫ ^ 2 := by rw [← Finset.mul_sum,one v hnorm,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rcases lt_or_ge j i with hj | hj
        · have hz : ⟪e j,v⟫ = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨j,hj⟩
          simp [hz]
        · exact mul_le_mul_of_nonneg_right (hr hj) (sq_nonneg _)
  · rintro b ⟨L, ht, hd, hb⟩
    let A : L →ₗ[ℝ] (Set.Ioi i → ℝ) :=
      LinearMap.pi fun j => (innerₗ (Ambient n) (e j.val : Ambient n)).comp L.subtype
    have hrank := A.finrank_range_add_finrank_ker
    have bound := A.range.finrank_le
    rw [finrank_pi,Fintype.card_Ioi,Fin.card_Ioi] at bound
    have := (finrank_pos_iff (R := ℝ) (M := A.ker)).mp (by omega)
    obtain ⟨u,hu⟩ := exists_ne (0 : A.ker)
    have hu' : u.val.val ≠ 0 := fun h => hu (Subtype.ext (Subtype.ext h))
    let w := (‖u.val.val‖⁻¹ : ℝ) • u.val.val
    have hw : w ∈ L := L.smul_mem _ u.val.property
    let v : tang x := ⟨w,ht hw⟩
    have hv : ‖v‖ = 1 := by
      change ‖w‖ = 1
      exact norm_smul_inv_norm (𝕜 := ℝ) hu'
    refine (hb w hw hv).trans ?_
    change Q (v : Ambient n) ≤ r i
    rw [hq v hv]
    calc
      _ ≤ ∑ j, r i * ⟪e j,v⟫ ^ 2 := Finset.sum_le_sum fun j _ => by
        rcases le_or_gt j i with hj | hj
        · exact mul_le_mul_of_nonneg_right (hr hj) (sq_nonneg _)
        · have hzero : ⟪(e j : Ambient n),u.val.val⟫ = 0 :=
            congrFun (LinearMap.mem_ker.mp u.property) ⟨j,hj⟩
          have hz : ⟪e j,v⟫ = 0 := by
            change ⟪(e j : Ambient n),w⟫ = 0
            rw [show w = (‖u.val.val‖⁻¹ : ℝ) • u.val.val from rfl,real_inner_smul_right,
              hzero,mul_zero]
          simp [hz]
      _ = _ := by rw [←Finset.mul_sum,one v hv,mul_one]

open ChouWang

theorem radiiForm_eq (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (v : Ambient n) :
    radiiForm s s x v = ⟪radii s x v,v⟫ := by
  let a' := fun t => ⟪gradient s (arc x v t),velocity x v t⟫
  have he : deriv (s ∘ arc x v) =ᶠ[𝓝 0] a' := by
    have hh' : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 3 s (arc x v t) := by
      apply (arc_deriv x v 0).continuousAt.eventually
      simpa using hh.eventually (by simp)
    filter_upwards [hh'] with t ht
    dsimp only [a']
    rw [inner_gradient_left]
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (arc_deriv x v t)).deriv
  have dG := along_arc ((grad_reg hh).differentiableAt (by simp)) v
  have hd : HasDerivAt a' (⟪radii s x v,v⟫ - s x) 0 := by
    apply (dG.inner ℝ (velocity_deriv x v)).congr_deriv
    simp only [Function.comp_apply,arc_zero,inner_neg_right,velocity_zero]
    rw [radial ho hh]
    unfold radii
    ring
  rw [radiiForm, he.deriv_eq, hd.deriv, sub_add_cancel]

theorem radii_on_tangent (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (v : Ambient n) : radii s x v ∈ tang x := by
  rw [mem_tang,real_inner_comm]
  exact radial_pair ho hh _

def tangentMap (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) : tang x →ₗ[ℝ] tang x :=
  (radii s x).toLinearMap.restrict fun y _ => radii_on_tangent ho hh y

theorem tangentMap_symm (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) : (tangentMap ho hh).IsSymmetric := by
  intro v w
  rw [real_inner_comm (tangentMap ho hh w) v]
  exact hessian_symm hh _ _

theorem spectral_resolution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (hd : finrank ℝ V = n) (T : V →ₗ[ℝ] V) (hs : T.IsSymmetric) :
    ∃ (r : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ V),
      Monotone r ∧ (∀ i, T (e i) = r i • e i) ∧
        ∀ v, ⟪T v,v⟫ = ∑ i, r i * ⟪e i,v⟫ ^ 2 := by
  let r (i : Fin n) := hs.eigenvalues hd i.rev
  let e := (hs.eigenvectorBasis hd).reindex Fin.revPerm
  have he (i : Fin n) : T (e i) = r i • e i := by
    unfold e
    rw [OrthonormalBasis.reindex_apply,Fin.revPerm_symm]
    exact hs.apply_eigenvectorBasis hd i.rev
  refine ⟨r,e,fun _ _ hle => hs.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hle),he,fun v => ?_⟩
  rw [← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs v (e i),he,real_inner_smul_right,real_inner_comm v (e i),sq,mul_assoc]

/-- Every solution of the sphere equation admits the orthonormal principal
frame used on page 5, with the original Rayleigh radii in increasing order. -/
theorem principal_frame {r : Fin n → ℝ} (hx : ‖x‖ = 1)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (hr : HasRadii x (radiiForm s s x) r) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (tang x),
      ∀ i, radii s x (e i) = r i • (e i : Ambient n) := by
  obtain ⟨r',e,hmon,he,hs⟩ :=
    spectral_resolution (tang_dim hx) (tangentMap ho hh) (tangentMap_symm ho hh)
  have heq : r = r' := by
    apply hr.unique
    apply rayleigh hx e hmon
    intro v _
    rw [radiiForm_eq ho hh]
    exact hs v
  subst r
  exact ⟨e,fun i => congrArg Subtype.val (he i)⟩

end PrescribedLp.Gradient

