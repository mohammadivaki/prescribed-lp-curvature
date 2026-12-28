import PrescribedLp.JointBounds

/-! # The uniform positive lower bound and C⁴ norm of a path of data -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {f : Ambient n → ℝ}

open PrescribedLp.Uniform
variable {g : Ambient n → ℝ} {a M : ℝ}
set_option maxHeartbeats 650000

open NormedSpace

theorem on_unit {x : Ambient n} (hx : ‖x‖ = 1) :
    NormedSpace.normalize x = x := by simp [NormedSpace.normalize,hx]

theorem path_data {G : ℝ → Ambient n → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 4 (Function.uncurry G) (t,x))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, Positive (G t)) :
    ∃ a M, 0 < a ∧ 0 < M ∧ ∀ t ∈ Icc (0:ℝ) 1,
      Datum 4 (G t ∘ NormedSpace.normalize) a M := by
  let F (t : ℝ) := G t ∘ NormedSpace.normalize
  have hh : SmoothFamily G := fun _ ht _ hx => (hd _ ht _ hx).of_le (by norm_num)
  obtain ⟨a,_,ha,_,hl⟩ := hh.bounds hp
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : Ambient n) (hx : x ≠ 0) :
      ContDiffAt ℝ 4 (Function.uncurry F) (t,x) := by
    have hc : ContDiffAt ℝ 4 NormedSpace.normalize x :=
      ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    exact (hd t ht _ (norm_normalize hx)).comp
      (f:=fun a : ℝ × Ambient n => (a.1,NormedSpace.normalize a.2)) (t,x)
      (contDiffAt_fst.prodMk (hc.comp (f:=Prod.snd) (t,x) contDiffAt_snd))
  obtain ⟨M,hM,hb⟩ := path_norm (F:=F) (m:=4) (fun t ht x hx =>
    hr t ht x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)))
  refine ⟨a,M,ha,hM,fun t ht => ⟨⟨?_,?_,hb _ ht⟩,?_⟩⟩
  · intro r hr y _
    simp only [Function.comp_apply,normalize_smul_of_pos hr,pow_zero,one_smul]
  · intro x hx
    exact (hr t ht _ hx).comp (f:=fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  · intro x hx
    rw [Function.comp_apply,on_unit hx]
    exact (hl _ ht _ hx).1

theorem blend_regular (hg : EK.Smooth 4 g) (t : ℝ) (x : Ambient n) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ 4 (Function.uncurry (blend g)) (t,x) :=
  (contDiffAt_fst.mul ((hg x hx).comp (t,x) contDiffAt_snd)).add (contDiffAt_const.sub contDiffAt_fst)

theorem datum_mono {b N : ℝ} (h : Datum m f a M) (hb : b ≤ a) (hN : M ≤ N) :
    Datum m f b N :=
  ⟨⟨h.scale,h.smooth,fun _ hi _ hx => (h.bound _ hi _ hx).trans hN⟩,
    fun _ hx => hb.trans (h.lower_bound _ hx)⟩

end PrescribedLp.Spherical
