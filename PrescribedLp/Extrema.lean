import PrescribedLp.GradientEstimate
import PrescribedLp.Height

/-! # The estimates at extrema in (2.2) and the eigenvector in (2.3) -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient ChouWang Metric

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000
open InnerProductSpace

/-- The factor on the right in (2.2) is the inverse binomial coefficient. -/
theorem eq_2_2 (hk : k ≤ n) (hf : Positive f) (h : Prescribed k p f s)
    {r R m M : ℝ} (hr : IsLeast (s '' Metric.sphere 0 1) r)
    (hR : IsGreatest (s '' Metric.sphere 0 1) R)
    (hm : IsLeast (f '' Metric.sphere 0 1) m) (hM : IsGreatest (f '' Metric.sphere 0 1) M) :
    R ^ (p - k - 1) ≤ (n.choose k : ℝ)⁻¹ / m ∧
    (n.choose k : ℝ)⁻¹ / M ≤ r ^ (p - k - 1) := by
  obtain ⟨x,hx,rfl⟩ := hR.1
  obtain ⟨y,hy,rfl⟩ := hr.1
  have hx' := mem_sphere_zero_iff_norm.mp hx
  have hy' := mem_sphere_zero_iff_norm.mp hy
  have hl := h.max_bound hf hx' (fun z hz => hR.2 (mem_image_of_mem _
    (mem_sphere_zero_iff_norm.mpr hz)))
  have hu := h.min_bound hf hy' (fun z hz => hr.2 (mem_image_of_mem _
    (mem_sphere_zero_iff_norm.mpr hz)))
  have hm' : 0 < m := by
    obtain ⟨z,hz,rfl⟩ := hm.1
    exact hf z (mem_sphere_zero_iff_norm.mp hz)
  have hc := choose_pos hk
  rw [show p - (k:ℝ) - 1 = -((k:ℝ)+1-p) by ring,Real.rpow_neg (h.2.1 x hx').le,
    Real.rpow_neg (h.2.1 y hy').le,div_eq_mul_inv,div_eq_mul_inv,← mul_inv,← mul_inv]
  constructor
  · simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hc hm')
      ((mul_le_mul_of_nonneg_left (hm.2 (mem_image_of_mem _ hx)) hc.le).trans hl)
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos (h.2.1 _ hy') _)
    (hu.trans (mul_le_mul_of_nonneg_left (hM.2 (mem_image_of_mem _ hy)) hc.le))

namespace Gradient

theorem critical_direction (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (hx : ‖x‖ = 1) (hs : 0 < s x)
    (hv : ‖u‖ = 1) (ht : ⟪x,u⟫ = 0)
    (hmax : ∀ y, ‖y‖ = 1 → ‖gradient s y‖ ^ 2 / s y ^ γ ≤ ‖gradient s x‖ ^ 2 / s x ^ γ) :
    ⟪radii s x (tangential s x),u⟫ =
      γ * ‖gradient s x‖ ^ 2 / (2 * s x) * ⟪tangential s x,u⟫ := by
  let a := s ∘ arc x u
  let b := fun t => ‖gradient s (arc x u t)‖ ^ 2
  have da := along_arc (hh.differentiableAt (by simp)) u
  have db := (along_arc ((grad_reg hh).differentiableAt (by simp)) u).norm_sq
  have ha : 0 < a 0 := by simpa [a]
  have hm : IsLocalMax (fun t => b t / a t ^ γ) 0 :=
    arc_max (h:=fun y => ‖gradient s y‖ ^ 2 / s y ^ γ) hx hv ht hmax
  have he := hm.hasDerivAt_eq_zero (db.div (da.rpow_const (p:=γ) (.inl ha.ne'))
    (Real.rpow_pos_of_pos ha γ).ne')
  simp only [a,Function.comp_apply,arc_zero] at he
  rw [Real.rpow_sub_one hs.ne' γ,← inner_gradient_left] at he
  have hn := Real.rpow_pos_of_pos hs γ
  field_simp at he
  rw [tangential,map_sub,map_smul,radial_zero ho hh,smul_zero,sub_zero,inner_sub_left,
    real_inner_smul_left,ht,mul_zero,sub_zero,hessian_symm hh,real_inner_comm]
  unfold radii
  field_simp
  linarith only [he]

theorem critical_eigenvector (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (hx : ‖x‖ = 1) (hs : 0 < s x)
    (hmax : ∀ y, ‖y‖ = 1 → ‖gradient s y‖ ^ 2 / s y ^ γ ≤ ‖gradient s x‖ ^ 2 / s x ^ γ) :
    radii s x (tangential s x) = (γ * ‖gradient s x‖ ^ 2 / (2 * s x)) • tangential s x := by
  let c := γ * ‖gradient s x‖ ^ 2 / (2 * s x)
  let v := radii s x (tangential s x) - c • tangential s x
  by_contra he
  have hn : v ≠ 0 := sub_ne_zero.mpr he
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hn
  have ht : ⟪x,w⟫ = 0 := by
    unfold w v
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,tangent_orth ho hh hx,
      real_inner_comm,radial_pair ho hh,mul_zero,sub_zero,mul_zero]
  have hz : ⟪v,w⟫ = 0 := by
    unfold v
    rw [inner_sub_left,real_inner_smul_left,critical_direction ho hh hx hs hw ht hmax]
    exact sub_self _
  rw [show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_right] at hz
  exact hn ((inner_self_eq_zero (𝕜:=ℝ)).mp
    ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))))

end Gradient

/-- At the maximum in Lemma 2.2, take e₁ in the direction of the spherical
gradient. If the maximum is greater than R^(2-γ), this direction exists. -/
theorem eq_2_3 (hx : ‖x‖ = 1) (hs : Positive s)
    (hh : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y) (hγ : γ ≤ 2)
    (hR : ∀ y, ‖y‖ = 1 → s y ≤ R)
    (hmax : ∀ y, ‖y‖ = 1 →
      (s y ^ 2 + ‖sphericalGradient s y‖ ^ 2) / s y ^ γ ≤
      (s x ^ 2 + ‖sphericalGradient s x‖ ^ 2) / s x ^ γ)
    (hstrict : R ^ (2-γ) < (s x ^ 2 + ‖sphericalGradient s x‖ ^ 2) / s x ^ γ) :
    let G := sphericalGradient s x
    let e := ‖G‖⁻¹ • G
    let a := γ * (s x ^ 2 + ‖G‖ ^ 2) / (2 * s x)
    G ≠ 0 ∧ ‖e‖ = 1 ∧ ⟪x,e⟫ = 0 ∧ radii (extend s) x G = a • G ∧
      radiiForm s s x e = a := by
  have hn : sphericalGradient s x ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      ← Real.rpow_two,← Real.rpow_sub (hs _ hx)] at hstrict
    exact hstrict.not_ge (Real.rpow_le_rpow (hs x hx).le (hR x hx) (sub_nonneg.mpr hγ))
  have hr (y) (hy : ‖y‖ = 1) : ‖gradient (extend s) y‖ ^ 2 =
      s y ^ 2 + ‖sphericalGradient s y‖ ^ 2 := by
    rw [norm_gradient_sq (extend_homogeneous _) (extend_regular hy (hh _ hy)) hy,
      extend_eq _ hy,extend_tangential hy (hh _ hy)]
  have he := critical_eigenvector (γ:=γ) (extend_homogeneous s) (extend_regular hx (hh _ hx))
    hx (by rw [extend_eq _ hx]; exact hs _ hx) (by
      intro y hy
      rw [hr _ hy,hr _ hx,extend_eq _ hx,extend_eq _ hy]
      exact hmax _ hy)
  rw [extend_tangential hx (hh _ hx),hr _ hx,extend_eq _ hx] at he
  let e := ‖sphericalGradient s x‖⁻¹ • sphericalGradient s x
  have hu : ‖e‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hn
  have ht : ⟪x,e⟫ = 0 := by
    unfold e
    rw [real_inner_smul_right,sphericalGradient_tangent _ hx,mul_zero]
  refine ⟨hn,hu,ht,he,?_⟩
  have heq : radiiForm s s x e = radiiForm (extend s) (extend s) x e := by
    rw [radiiForm,radiiForm,extend_arc _ hx hu ht,extend_eq _ hx]
  rw [heq,radiiForm_eq (extend_homogeneous _) (extend_regular hx (hh _ hx))]
  have heu : radii (extend s) x e =
      (γ * (s x ^ 2 + ‖sphericalGradient s x‖ ^ 2) / (2 * s x)) • e := by
    unfold e
    rw [map_smul,he,smul_comm]
  rw [heu,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

end PrescribedLp
