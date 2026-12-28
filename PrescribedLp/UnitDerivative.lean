import PrescribedLp.Homotopy
import PrescribedLp.SpectrumSpeed

/-! # The linearized auxiliary operator at the unit sphere -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {k : ℕ} {q t : ℝ} {g : Ambient n → ℝ} {d : H n α ℝ}


open Bundle CovariantDerivative InnerProductSpace Finset
open scoped Manifold

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

set_option maxHeartbeats 850000

theorem trace_laplace (u : C2 n α) (p : RoundSphere n)
    (e : OrthonormalBasis (Fin n) ℝ (tang p.val)) :
    ∑ i, hessian u p (e i) (e i) =
      Manifold.laplaceBeltrami (𝓡 n) (lift u ∘ Subtype.val) p := by
  let A : TangentSpace (𝓡 n) p ≃ₗᵢ[ℝ] tang p.val := sphereTangentEquiv p
  let b := e.map A.symm
  have hb (a : Fin n) : mvfderiv (𝓡 n) (Subtype.val : RoundSphere n → Ambient n) p (b a) =
      (e a).val := by
    rw [mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv]
    exact congrArg Subtype.val (A.apply_symm_apply (e a))
  rw [Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) _ _ b]
  refine sum_congr rfl fun a _ => ?_
  rw [hessian_comp_coe_sphere (lift_reg u (point_ne p)),real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one,one_pow,mul_one,inner_gradient_left,hb,iteratedFDeriv_two_apply]
  have hr : fderiv ℝ (lift u) p p = 0 := by rw [lift_eq,fderiv_sphereExtend_self]
  rw [hr,sub_zero,second_coe]
  rfl

theorem hessian_of_one {u : C2 n α} (hu : ∀ p : RoundSphere n, value u p = 1)
    (p : RoundSphere n) : hessian u p = 0 := by
  have he : lift u =ᶠ[𝓝 p.val] fun _ => (1:ℝ) := by
    filter_upwards [eventually_ne_nhds (point_ne p)] with x hx
    rw [lift_point _ hx,hu]
  rw [← second_coe,he.fderiv.fderiv_eq]
  simp

theorem speedWeight_one (hk0 : 0 < k) (hk : k ≤ n) (i : Fin n) :
    speedWeight k (fun _ : Fin n => 1) i = 1 / (n:ℝ) := by
  rw [speedWeight,speed_const hk hk0.ne' one_pos,logWeight_one hk]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  field_simp

theorem unit_derivative {b : Input n α} (h : Admissible b)
    (hv : ∀ p, b.1.1 p = 1) (hg : ∀ p, b.1.2 p = 1) (hu : ∀ p, value b.2 p = 1)
    (hk0 : 0 < k) (hk : k ≤ n) (hα : 0 < α) (hα' : α ≤ 1) {v : H n α ℝ} {w : C2 n α}
    (hd : fderiv ℝ (residual k q hα') b ((v,0),w) = 0) (p : RoundSphere n) :
    q * lift w p - (1 / (n:ℝ)) * Manifold.laplaceBeltrami (𝓡 n) (lift w ∘ Subtype.val) p =
      ((1 / (n:ℝ)) * n + 1) * v p := by
  obtain ⟨r,e,hp⟩ := principal_exists b.2 p (b.1.1 p)
  have hr : r = fun _ => 1 := funext fun i => by
    rw [← hp.eigen,hessian_of_one hu,hv]
    simp
  have he := h.linearize hk q hα hα' hp ((v,0),w)
  rw [hd,HolderSpace.zero_apply,hr,hu,hv,hg] at he
  simp only [deltaPower,Real.one_rpow,one_pow,mul_one,mul_zero,
    one_mul,add_zero,div_one,speedWeight_one hk0 hk,← mul_sum,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,trace_laplace] at he
  rw [lift_coe]
  linarith

end PrescribedLp.Spherical
