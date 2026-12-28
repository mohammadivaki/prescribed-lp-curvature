import PrescribedLp.Band

/-! # The common lower support on each ray -/

open Metric Filter Topology Set
noncomputable section
namespace PrescribedLp.EK
open PrescribedLp.Gradient Isotropic

abbrev Args := ℝ × ℝ × ℝ

def SmoothLaw (φ : Args → ℝ) : Prop :=
  ∀ z, 0 < z.1 → 0 < z.2.1 → 0 < z.2.2 → ContDiffAt ℝ 2 φ z

variable {n : ℕ} {m M U L : ℝ} {x X : Ambient n}
    {s v f : Ambient n → ℝ} {φ : Args → ℝ}

structure Field (s : Ambient n → ℝ) (m M : ℝ) : Prop extends Bounds s M where
  lower : ∀ x, ‖x‖ = 1 → m ≤ s x

abbrev Input (n : ℕ) := Ambient n × Args × (Ambient n × ℝ)

def inputs (s v f : Ambient n → ℝ) (X : Ambient n) (W : ℝ) (y : Ambient n) : Input n :=
  (y,(extend s y,extend v y,extend f y),(X,W))

def box (n : ℕ) (m M L : ℝ) : Set (Input n) :=
  let I := Icc (m/4) (3*M)
  band n ×ˢ (I ×ˢ I ×ˢ I) ×ˢ (sphere 0 1 ×ˢ Icc 0 L)

theorem compact_box (n : ℕ) (m M L : ℝ) : IsCompact (box n m M L) :=
  (band_compact n).prod ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
    ((isCompact_sphere _ _).prod isCompact_Icc))

theorem input_mem (hm : 0 < m) (hs : Field s m M) (hv : Field v m M) (hf : Field f m M)
    (hx : x ∈ band n) (hX : ‖X‖ = 1) {W : ℝ} (hW : W ∈ Icc 0 L) :
    inputs s v f X W x ∈ box n m M L :=
  ⟨hx,⟨hs.ext_range hs.lower hm.le hx, hv.ext_range hv.lower hm.le hx,
    hf.ext_range hf.lower hm.le hx⟩,by simp [inputs,hX],hW⟩

theorem input_bound (hs : Field s m M) (hv : Field v m M)
    (hf : Field f m M) (hx : x ∈ band n) (X : Ambient n) (W : ℝ) :
    JetBound (inputs s v f X W) x (max 1 (8*M)) := by
  have hb (g : Ambient n → ℝ) (hg : Field g m M) :=
    (hg.jet hx).mono (le_max_right 1 _)
  exact (JetBound.identity x (le_max_left _ _)).prod
    (((hb s hs).prod ((hb v hv).prod (hb f hf))).prod
      (JetBound.const x (X,W) (by positivity)))

def frozen (φ : Args → ℝ) (U : ℝ) (z : Input n) : ℝ :=
  let r := ‖z.1‖
  let a := z.2.1.1 / r
  let b := z.2.1.2.1 / r
  let c := z.2.1.2.2 / r
  let X := z.2.2.1
  let W := z.2.2.2
  r⁻¹ * (φ (a,b,c) + W*(a-b) - (1+W)*U*‖X - normal z.1‖^2)

theorem frozen_smooth (hφ : SmoothLaw φ) (hm : 0 < m) (z : Input n)
    (hz : z ∈ box n m M L) : ContDiffAt ℝ 2 (frozen φ U) z := by
  have hn := band_ne hz.1
  have hr := norm_pos_iff.mpr hn
  have hs : ContDiffAt ℝ 2 (fun p : Input n => ‖p.1‖) z := contDiffAt_fst.norm ℝ hn
  have hv : ContDiffAt ℝ 2 (fun p : Input n => normal p.1) z :=
    (hs.inv hr.ne').smul contDiffAt_fst
  have ha : ContDiffAt ℝ 2 (fun p : Input n => p.2.2.1) z := contDiffAt_snd.snd.fst
  have hi : ContDiffAt ℝ 2 (fun p : Input n => p.2.1) z := contDiffAt_snd.fst
  have h₁ := hi.fst.div hs hr.ne'
  have h₂ := hi.snd.fst.div hs hr.ne'
  have h₃ := hi.snd.snd.div hs hr.ne'
  have hpos : 0 < m/4 := by positivity
  have hc := (hφ (z.2.1.1/‖z.1‖,z.2.1.2.1/‖z.1‖,z.2.1.2.2/‖z.1‖)
    (div_pos (hpos.trans_le hz.2.1.1.1) hr) (div_pos (hpos.trans_le hz.2.1.2.1.1) hr)
    (div_pos (hpos.trans_le hz.2.1.2.2.1) hr)).comp z (h₁.prodMk (h₂.prodMk h₃))
  have hw : ContDiffAt ℝ 2 (fun p : Input n => p.2.2.2) z := contDiffAt_snd.snd.snd
  exact (hs.inv hr.ne').mul ((hc.add (hw.mul (h₁.sub h₂))).sub
    (((contDiffAt_const.add hw).mul contDiffAt_const).mul ((ha.sub hv).norm_sq ℝ)))

def support (φ : Args → ℝ) (U : ℝ) (s v f : Ambient n → ℝ) (X : Ambient n) (W : ℝ) :=
  frozen φ U ∘ inputs s v f X W

theorem support_eq (φ : Args → ℝ) (U : ℝ) (s v f : Ambient n → ℝ) (X : Ambient n)
    (W : ℝ) (hx : x ≠ 0) :
    support φ U s v f X W x = ‖x‖⁻¹ *
      (φ (s (normal x),v (normal x),f (normal x)) + W * (s (normal x) - v (normal x)) -
        (1+W)*U*dist X (normal x)^2) := by
  simp only [support,Function.comp_apply,inputs,frozen,extend,normal,dist_eq_norm,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx)]

theorem support_bound (n : ℕ) (hφ : SmoothLaw φ) (hm : 0 < m) (M : ℝ)
    (U L : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ {s v f : Ambient n → ℝ}, Field s m M → Field v m M → Field f m M →
      ∀ {X : Ambient n} {W : ℝ}, ‖X‖ = 1 → W ∈ Icc 0 L →
      ∀ x ∈ band n, JetBound (support φ U s v f X W) x B := by
  obtain ⟨C,hC,hb⟩ := JetBound.on_compact (compact_box n m M L)
    (frozen_smooth (U:=U) hφ hm)
  let A := max 1 (8*M)
  refine ⟨C*A + C*A*A,by unfold A; positivity,?_⟩
  intro s v f hs hv hf X W hX hW x hx
  exact (hb _ (input_mem hm hs hv hf hx hX hW)).comp (input_bound hs hv hf hx X W)

end PrescribedLp.EK
