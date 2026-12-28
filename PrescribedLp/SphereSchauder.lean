import PrescribedLp.HigherSchauder
import PrescribedLp.HolderRepresentation
import PrescribedLp.Rays

/-! # Schauder regularity on the sphere -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000


theorem ClassOn.radial {b : H n α ℝ} (hf : ClassOn m β f) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hb : ∀ p : RoundSphere n, b p = f p) (j : ℕ) :
    ClassOn m β (Spherical.radial j b) := by
  intro x hx
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hc : ContDiffAt ℝ (m+1) (fun y : Ambient n => (‖y‖⁻¹ ^ j : ℝ)) x :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).pow _
  have hδ := NNReal.coe_pos.mpr hβ
  have hδ' : (β:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hβ'
  have ht := holder_mul hδ hδ' (HolderRegularAt.of_contDiff hδ' hc)
    (hf.normalize hβ hβ' x hx)
  apply ht.congr
  filter_upwards [eventually_ne_nhds hn] with y hy
  rw [radial_eq _ _ hy,hb]
  rfl

variable {T : Lin n α} {A : Coef n α} {c : H n α ℝ} {w : C2 n α}

theorem Represents.positiveNear (h : Represents T A c) (hx : ‖x‖ = 1) :
    positiveNear (radialMatrix A) x := by
  obtain ⟨l,L,hA⟩ := h.elliptic
  let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have he := radial_elliptic hA (ball_outer p)
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ) < 2*(1/4))] with y hy
  intro ξ hξ
  exact lt_of_lt_of_le (mul_pos he.1 (pow_pos (norm_pos_iff.mpr hξ) _)) ((he.2.2 hy).1 ξ)

theorem Represents.principal (h : Represents T A c) (w : C2 n α) (hx : x ≠ 0) :
    principalPart (radialMatrix A) (lift w) x =
      radial 2 c x * lift w x - radial 2 (T w) x := by
  rw [principalPart_eq (lift_reg w hx)]
  have he := h.eq_at w hx
  simp only [map_zero,add_zero,neg_mul,smul_eq_mul] at he
  unfold contract radialMatrix
  simp only [Matrix.of_apply]
  linarith only [he]

theorem Represents.higher (h : Represents T A c) (hβ : 0 < β) (hβ' : β < 1)
    (hw : EK.Smooth (m+2) (lift w)) (hA : ∀ i j, ClassOn m β (radial 0 (A i j)))
    (hc : ClassOn m β (radial 2 c)) (hf : ClassOn m β (radial 2 (T w))) :
    ClassOn (m+2) β (lift w) := by
  have hδ := NNReal.coe_pos.mpr hβ
  have hδ' : (β:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hβ'.le
  intro x hx
  apply higher_schauder hβ hβ' (h.positiveNear hx) (hw x hx) (fun i j => hA i j x hx)
  have hl := HolderRegularAt.of_contDiff (m:=m) hδ' ((hw x hx).of_le (by gcongr; norm_num))
  apply (holder_sub hδ hδ' (holder_mul hδ hδ' (hc _ hx) hl) (hf _ hx)).congr
  exact (eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).mono
    fun _ hy => h.principal w hy

end PrescribedLp.Spherical
