import PrescribedLp.DatumDerivative

/-! # The linearized solutions under rotations -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000

variable {d D : Pair n α} {U W : C2 n α} {r : Fin n → ℝ} {p : RoundSphere n}
  {e : OrthonormalBasis (Fin n) ℝ (tang p.val)} {ζ Z : H n α ℝ}


theorem Matches.varied (hm : Matches d v g) (hz : ∀ p : RoundSphere n, ζ p = b p) (t : ℝ) :
    Matches (Spherical.varied d ζ t) v (fun x => g x + t * b x) := by
  constructor
  · intro p
    simp only [Spherical.varied,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero,hm.shift]
  · intro p
    simp only [Spherical.varied,Prod.snd_add,Prod.smul_snd,HolderSpace.add_apply,HolderSpace.smul_apply,
      hm.datum,hz,smul_eq_mul]

theorem lift_response {x : Ambient n} (hx : x ≠ 0)
    (hd : HasDerivAt (solve k q ∘ varied d ζ) (response k q d ζ) 0) :
    HasDerivAt (fun t => lift (solve k q (varied d ζ t)) x) (lift (response k q d ζ) x) 0 := by
  simp only [lift_point _ hx]
  exact (HolderSpace.evalCLM (point x hx)).hasFDerivAt.comp_hasDerivAt 0
    (value.hasFDerivAt.comp_hasDerivAt 0 hd)

theorem response_move (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (A : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (h : Solves k q d U) (h' : Solves k q D W)
    (hm : Matches d v g) (hm' : Matches D (v ∘ A) (g ∘ A))
    (hz : ∀ p : RoundSphere n, ζ p = b p) (hz' : ∀ p : RoundSphere n, Z p = b (A p))
    (hx : x ≠ 0) : lift (response k q D Z) x = lift (response k q d ζ) (A x) := by
  obtain ⟨hd,hs⟩ := h.varied hk0 hk hq hα hα' ζ
  obtain ⟨hD,hS⟩ := h'.varied hk0 hk hq hα hα' Z
  have hn := hk0.trans_le hk
  apply (lift_response hx hD).unique
  apply (lift_response (A.map_ne_zero_iff.mpr hx) hd).congr_of_eventuallyEq
  filter_upwards [hs,hS] with t ht ht'
  have hu := ht.auxiliary hn hk hα'.le (hm.varied hz t)
  have hw := ht'.auxiliary hn hk hα'.le (hm'.varied (b:=b ∘ A) hz' t)
  obtain ⟨hv,hg⟩ := ht.1.positive (hm.varied hz t)
  exact lifted_equality hu hv hg hk hq A hw hx

theorem response_hessian (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (p : RoundSphere n) (hx : x ≠ 0)
    (h : Solves k q d U) (h' : Solves k q D W)
    (hm : Matches d v g) (hm' : Matches D (v ∘ turn p x) (g ∘ turn p x))
    (hz : ∀ y : RoundSphere n, ζ y = b y) (hz' : ∀ y : RoundSphere n, Z y = b (turn p x y)) :
    fderiv ℝ (fderiv ℝ (lift (response k q d ζ))) x =
      reconstruct p (x,response k q D Z) := by
  let A := rotation p x
  let w := response k q D Z
  let u := response k q d ζ
  have he : lift w =ᶠ[𝓝 p.val] lift u ∘ asMap A :=
    (eventually_ne_nhds (point_ne p)).mono fun _ hy =>
      response_move hk0 hk hq hα hα' A h h' hm hm' hz hz' hy
  have hn : asMap A p ≠ 0 := norm_ne_zero_iff.mp
    (((A.norm_map p.val).trans (norm_sphere_point p)).trans_ne one_ne_zero)
  have hh : fderiv ℝ (fderiv ℝ (lift u)) (A p) = transform (asMap A.symm) (hessian w p) := by
    rw [← second_coe,he.fderiv.fderiv_eq]
    ext v w'
    rw [transform_apply,deriv₂_comp (asMap A).contDiff.contDiffAt (lift_reg u hn)]
    simp [ContinuousLinearMap.fderiv]
  unfold A at hh
  rw [rotation_point p hx] at hh
  have hl := (lift_ray u).second (point_ne (point x hx)) (norm_pos_iff.mpr hx)
  rw [point_mul hx] at hl
  exact hl.trans (congrArg ((‖x‖⁻¹ ^ 2 : ℝ) • ·) hh)

end PrescribedLp.Spherical
