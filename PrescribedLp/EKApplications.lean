import PrescribedLp.EKHolder
import PrescribedLp.Selection

/-! # The estimates in §2 and §3 imply a uniform Hölder bound -/

open Metric Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp.EK
open PrescribedLp.Gradient Isotropic Trace ChouWang

variable {n k : ℕ} {m M A p q : ℝ} {x : Ambient n}
    {s v f : Ambient n → ℝ}

def prescribedLaw (n k : ℕ) (p : ℝ) (z : Args) :=
  z.1 ^ (exponent k p) * ((n.choose k:ℝ) * z.2.2) ^ (k:ℝ)⁻¹ / z.2.1

def auxiliaryLaw (q : ℝ) (z : Args) := z.1 ^ q * z.2.2 / z.2.1

theorem prescribed_smooth (hk : k ≤ n) (p : ℝ) : SmoothLaw (prescribedLaw n k p) := by
  intro z hs hv hf
  have hc : ContDiffAt ℝ 2 (fun z : Args => (n.choose k:ℝ)*z.2.2) z :=
    contDiffAt_const.mul contDiffAt_snd.snd
  exact ((contDiffAt_fst.rpow contDiffAt_const hs.ne').mul
    (hc.rpow contDiffAt_const (mul_pos (choose_pos hk) hf).ne')).div contDiffAt_snd.fst hv.ne'

theorem auxiliary_smooth (q : ℝ) : SmoothLaw (auxiliaryLaw q) := by
  intro z hs hv _
  exact ((contDiffAt_fst.rpow contDiffAt_const hs.ne').mul contDiffAt_snd.snd).div
    contDiffAt_snd.fst hv.ne'

theorem Field.enlarge (h : Field s m M) {a b : ℝ} (ha : a ≤ m) (hb : M ≤ b) :
    Field s a b := ⟨h.toBounds.mono hb,fun x hx => ha.trans (h.lower x hx)⟩

theorem field_data_two (hm : 0 < m) (h : DataRange f m M) (hc : Smooth 2 f) :
    Field f m M := by
  refine ⟨⟨hc,fun x hx => ?_,fun x hx => (h x hx).2.2.1,
    fun x hx => (h x hx).2.2.2⟩,fun x hx => (h x hx).1⟩
  rw [abs_of_pos (hm.trans_le (h x hx).1)]
  exact (h x hx).2.1

theorem field_data (hm : 0 < m) (h : DataRange f m M) (hc : Smooth 3 f) :
    Field f m M := field_data_two hm h (hc.lower (by norm_num))

theorem field_solution (hA : 0 < A) (he : Estimates s A) (hs : Smooth 3 s) :
    Field s (1/A) A := by
  refine field_data (one_div_pos.mpr hA) ?_ hs
  intro x hx
  obtain ⟨hl,hu,hg,hd⟩ := he x hx
  exact ⟨hl,hu,hg,fun u hu ho => (hd u hu ho).2.2⟩

theorem field_auxiliary (hA : 0 < A) (he : AuxiliaryEstimates v s A) (hs : Smooth 3 s) :
    Field s (1/A) A := by
  refine field_data (one_div_pos.mpr hA) ?_ hs
  intro x hx
  obtain ⟨hl,hu,hd⟩ := he x hx
  refine ⟨hl,hu,?_,fun u hu ho => (hd u hu ho).2.1⟩
  let y := sphericalGradient s x
  by_cases hz : y = 0
  · change ‖y‖ ≤ A
    rw [hz,norm_zero]
    exact hA.le
  have ht := sphericalGradient_tangent s hx
  have hd' := (hd _ (norm_smul_inv_norm (𝕜 := ℝ) hz)
    (by rw [real_inner_smul_right,show ⟪x,y⟫ = 0 from ht,mul_zero])).1
  rw [first,(along_arc ((hs x hx).differentiableAt (by simp)) _).deriv] at hd'
  unfold y at hd'
  rw [map_smul,smul_eq_mul,← sphericalGradient_pair _ ht,real_inner_self_eq_norm_sq,sq] at hd'
  change |‖y‖⁻¹ * (‖y‖ * ‖y‖)| ≤ A at hd'
  rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz),abs_norm] at hd'
  exact hd'

theorem equation_prescribed (hk0 : 0 < k) (hk : k ≤ n) (hm : 0 < m) (hA : 0 < A)
    (hf : DataRange f m M) (hf₃ : Smooth 3 f) (hs : Smooth 4 s)
    (h : Prescribed k p f s) (he : Estimates s A) :
    Equation k (prescribedLaw n k p) s s f (min m (1/A)) (max M A) A := by
  have h₁ := (field_solution hA he (hs.lower (by norm_num))).enlarge
    (min_le_right m _) (le_max_right M _)
  have h₂ := (field_data hm hf hf₃).enlarge (min_le_left _ (1/A)) (le_max_left _ A)
  refine ⟨hs,h₁,h₁,h₂,fun x hx => ?_⟩
  obtain ⟨r,hr,hp,heq⟩ := h.2.2.2 _ hx
  have hb := (he x hx).2.2.2
  exact ⟨r,hr,fun i => ⟨(HasRadii.const hx (1/A)).mono hr
    (fun u hu ho => (hb u hu ho).1) i,hr.mono (HasRadii.const hx A)
    (fun u hu ho => (hb u hu ho).2.1) i⟩,
    (fixed_iff hk0.ne' hk (h.2.1 x hx) (hm.trans_le (hf x hx).1) p hp).mpr heq⟩

theorem equation_auxiliary (hA : 0 < A) (hv : Field v m M) (hf : Field f m M)
    (hs : Smooth 4 s) (h : Auxiliary k q v f s) (he : AuxiliaryEstimates v s A) :
    Equation k (auxiliaryLaw q) s v f (min m (1/A)) (max M A) A := by
  refine ⟨hs,(field_auxiliary hA he (hs.lower (by norm_num))).enlarge (min_le_right _ _)
    (le_max_right _ _),hv.enlarge (min_le_left _ _) (le_max_left _ _),
    hf.enlarge (min_le_left _ _) (le_max_left _ _),fun x hx => ?_⟩
  obtain ⟨r,hr,_,heq⟩ := h.2.2 _ hx
  have hb := (he x hx).2.2
  exact ⟨r,hr,fun i => ⟨(HasRadii.const hx (1/A)).mono hr
    (fun u hu ho => (hb u hu ho).2.2.1) i,hr.mono (HasRadii.const hx A)
    (fun u hu ho => (hb u hu ho).2.2.2) i⟩,heq⟩

theorem holder_prescribed (hk0 : 0 < k) (hk : k ≤ n) (p : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hA : 0 < A) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C ∧
      ∀ {s f : Ambient n → ℝ}, DataRange f m M → Smooth 3 f → Smooth 4 s →
      Prescribed k p f s → Estimates s A →
      ∀ x ∈ shell n, ∀ y ∈ shell n,
      ‖fderiv ℝ (fderiv ℝ (extend s)) y - fderiv ℝ (fderiv ℝ (extend s)) x‖ ≤
        C * dist y x ^ γ := by
  obtain ⟨γ,C,hγ,hγ',hC,h⟩ := hessian_holder hk0 hk (prescribed_smooth hk p)
    (lt_min hm (one_div_pos.mpr hA)) (hM.trans_le (le_max_left M A)) hA
  exact ⟨γ,C,hγ,hγ',hC,fun hf hc hs he hr => h (equation_prescribed hk0 hk hm hA hf hc hs he hr)⟩

theorem holder_auxiliary (hk0 : 0 < k) (hk : k ≤ n) (q : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hA : 0 < A) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C ∧
      ∀ {s v f : Ambient n → ℝ}, Field v m M → Field f m M → Smooth 4 s →
      Auxiliary k q v f s → AuxiliaryEstimates v s A →
      ∀ x ∈ shell n, ∀ y ∈ shell n,
      ‖fderiv ℝ (fderiv ℝ (extend s)) y - fderiv ℝ (fderiv ℝ (extend s)) x‖ ≤
        C * dist y x ^ γ := by
  obtain ⟨γ,C,hγ,hγ',hC,h⟩ := hessian_holder hk0 hk (auxiliary_smooth q)
    (lt_min hm (one_div_pos.mpr hA)) (hM.trans_le (le_max_left M A)) hA
  exact ⟨γ,C,hγ,hγ',hC,fun hv hf hs he hr => h (equation_auxiliary hA hv hf hs he hr)⟩

end PrescribedLp.EK
