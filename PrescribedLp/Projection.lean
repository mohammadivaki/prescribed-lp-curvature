import PrescribedLp.Height
import PrescribedLp.ChouWang

/-! # The plane of projection in Lemma 2.1

Take a direction p of minimum support and a direction q of maximum
support. In their plane the vertical direction is p and the horizontal
direction e is the normalized component of q orthogonal to p.
-/
open Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.ChouWang

variable {n : ℕ} {h : Ambient n → ℝ} {p q : Ambient n} {L : ℝ}

set_option maxHeartbeats 580000

/-- The planar projection P, written as the intersection of its supporting
half-planes. Here f is the restriction of the support function to the plane. -/
def projection (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | ∀ t, z.1 * cos t + z.2 * sin t ≤ f t}

/-- The horizontal component of Rq has length greater than R/√(n+1).
In particular, the horizontal support exceeds R/√(n+1). -/
theorem projection_direction (hτ : RadiusBounds h L) (he : SymmetricData h)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < h p) (hM : ∀ x, ‖x‖ = 1 → h x ≤ h q)
    (hbig : h q / h p > √(n + 1 : ℝ)) :
    ∃ e : Ambient n, ‖e‖ = 1 ∧ ⟪e,p⟫ = 0 ∧ h q / √(n + 1 : ℝ) < h e := by
  let d := √(n + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hR : 0 < h q := hr.trans_le (hM p hp)
  have hrd : h p < h q / d := (lt_div_iff₀ hd).mpr
    ((mul_comm (h p) d).trans_lt ((lt_div_iff₀ hr).mp hbig))
  have hlt : h p < h q := by
    have h1 : 1 ≤ d := one_le_sqrt.mpr (by simp)
    exact hrd.trans_le (div_le_self hR.le h1)
  have ht := unit_tangent_of_ne hq hp (fun hqp => hlt.ne (congrArg h hqp))
    (fun hqp => hlt.ne ((congrArg h hqp).trans (he q hq)))
  have hn : 0 < n := by
    obtain ⟨v,hv,hqv⟩ := ht
    rw [← tang_dim hq]
    apply (Module.finrank_pos_iff (R:=ℝ)).mpr
    refine ⟨⟨⟨v,mem_tang.mpr hqv⟩,0,?_⟩⟩
    intro hz
    have hz' : v = 0 := congrArg Subtype.val hz
    simp [hz'] at hv
  have hd2 : 2 ≤ d^2 := by
    unfold d
    rw [sq_sqrt (by positivity)]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  let b := h q * ⟪q,p⟫
  have hb : |b| ≤ h p := by
    have hl := hτ.compare hq ht hM (show ‖-p‖ = 1 by simpa)
    rw [inner_neg_right,he p hp,mul_neg] at hl
    exact abs_le.mpr ⟨neg_le.mp hl,hτ.compare hq ht hM hp⟩
  let w := h q • q - b • p
  have hw : ⟪w,p⟫ = 0 := by
    unfold w
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hp]
    unfold b
    ring
  have hw2 : ‖w‖^2 = h q^2 - b^2 := by
    unfold w
    rw [norm_sub_sq_real,norm_smul,norm_smul,hq,hp,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_right,real_inner_smul_left]
    unfold b
    ring
  have ha : h q / d < ‖w‖ := by
    have h2 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (h q / d))
    rw [← mul_pow,div_mul_cancel₀ _ hd.ne'] at h2
    have h3 := pow_lt_pow_left₀ (hb.trans_lt hrd) (abs_nonneg b) (by decide : 2 ≠ 0)
    rw [sq_abs] at h3
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w)
    linarith only [hw2,h2,h3]
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((div_pos hR hd).trans ha)
  let e := ‖w‖⁻¹ • w
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw0
  have hep : ⟪e,p⟫ = 0 := by unfold e; rw [real_inner_smul_left,hw,mul_zero]
  have hpe : ⟪p,e⟫ = 0 := (real_inner_comm e p).trans hep
  have hz : h q • q = ‖w‖ • e + b • p := by
    unfold e
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0)]
    exact (sub_add_cancel _ _).symm
  refine ⟨e,he1,hep,ha.trans_le ?_⟩
  have hcomp := hτ.compare hq ht hM he1
  rw [← real_inner_smul_left,hz] at hcomp
  simpa only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    he1,hpe,one_pow,mul_one,mul_zero,add_zero] using hcomp

/-- In the projection onto the plane spanned by e and p, the support line
with normal e meets the body at (h(e), b) with |b| ≤ h(p). -/
theorem support_point {e : Ambient n}
    (hτ : RadiusBounds h L) (he : SymmetricData h) (he₁ : ‖e‖ = 1)
    (hp : ‖p‖ = 1) (hep : ⟪e,p⟫ = 0) :
    ∃ b : ℝ, |b| ≤ h p ∧ (h e,b) ∈ projection (h ∘ arc e p) := by
  let f := h ∘ arc e p
  let b := deriv f 0
  let D (t : ℝ) := f t - (h e * cos t + b * sin t)
  have hper : Function.Periodic D (2*π) := by
    intro t
    simp only [D,f,Function.comp_apply,arc,cos_add_two_pi,sin_add_two_pi]
  have hpt (t : ℝ) : h e * cos t + b * sin t ≤ h (arc e p t) := by
    obtain ⟨a,ha,heq⟩ := hper.exists_mem_Ico two_pi_pos t (-π)
    change h e * cos t + b * sin t ≤ f t
    apply sub_nonneg.mp
    change 0 ≤ D t
    rw [heq]
    apply sub_nonneg.mpr
    obtain ⟨hf,hr⟩ := hτ.on_arc he₁ hp hep
    simpa only [f,b,Function.comp_apply,arc_zero] using
      arc_support hf hr (a:=a) ⟨ha.1,by linarith [ha.2]⟩
  refine ⟨b,abs_le.mpr ⟨?_,?_⟩,hpt⟩
  · have hl : -b ≤ h p := by simpa [arc,he p hp] using hpt (-(π/2))
    exact neg_le.mp hl
  · simpa [arc] using hpt (π/2)

end PrescribedLp.ChouWang
