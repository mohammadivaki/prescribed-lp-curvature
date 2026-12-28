import PrescribedLp.SupportLinearization

/-! # The derivative with respect to the datum in (3.2) -/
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


def varied (d : Pair n α) (ζ : H n α ℝ) (t : ℝ) := d + t • ((0,ζ) : Pair n α)

@[simp] theorem varied_zero (d : Pair n α) (ζ : H n α ℝ) : varied d ζ 0 = d := by
  simp [varied]

theorem varied_deriv (d : Pair n α) (ζ : H n α ℝ) :
    HasDerivAt (varied d ζ) (0,ζ) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).smul_const ((0,ζ) : Pair n α)).const_add d
  rw [one_smul] at hh
  exact hh

def response (k : ℕ) (q : ℝ) (d : Pair n α) (ζ : H n α ℝ) :=
  fderiv ℝ (solve k q) d (0,ζ)

theorem Solves.response_smooth (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (ζ : H n α ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (response k q)) (d,ζ) := by
  have hd := (h.implicit hk0 hk hq hα hα').1
  exact ((hd.fderiv_right (m:=∞) (by simp)).comp (d,ζ) contDiffAt_fst).clm_apply
    (contDiffAt_const.prodMk contDiffAt_snd)

theorem Solves.varied (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (ζ : H n α ℝ) :
    HasDerivAt (solve k q ∘ Spherical.varied d ζ) (response k q d ζ) 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, Solves k q (Spherical.varied d ζ t)
      (solve k q (Spherical.varied d ζ t)) := by
  obtain ⟨hd,hs⟩ := h.implicit hk0 hk hq hα hα'
  have he : HasFDerivAt (solve k q) (fderiv ℝ (solve k q) d) (Spherical.varied d ζ 0) := by
    rw [varied_zero]
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  exact ⟨he.comp_hasDerivAt _ (varied_deriv d ζ),
    (varied_deriv d ζ).continuousAt.eventually (by rwa [varied_zero])⟩

theorem Solves.response_zero (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (ζ : H n α ℝ) :
    fderiv ℝ (residual k q hα'.le) (d,U) ((0,ζ),response k q d ζ) = 0 := by
  let G (t : ℝ) := (Spherical.varied d ζ t,solve k q (Spherical.varied d ζ t))
  obtain ⟨hd,hs⟩ := h.varied hk0 hk hq hα hα' ζ
  have hh : HasDerivAt G ((0,ζ),response k q d ζ) 0 := (varied_deriv d ζ).prodMk hd
  have ha := h.admissible (hk0.trans_le hk)
  have he : HasFDerivAt (residual k q hα'.le) (fderiv ℝ (residual k q hα'.le) (d,U)) (G 0) := by
    rw [show G 0 = (d,U) by simp only [G,varied_zero,h.eq hk hq]]
    exact ((ha.smooth hk q hα'.le).differentiableAt (by simp)).hasFDerivAt
  have hz : residual k q hα'.le ∘ G =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hs] with t ht
    have hm := matches_unpack (Spherical.varied d ζ t)
    exact ((ht.admissible (hk0.trans_le hk)).iff_zero hk hα'.le hm.shift hm.datum).mp ht.2
  exact (he.comp_hasDerivAt _ hh).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)

theorem Solves.response_eq (h : Solves k q d U) (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < 1) (hm : Matches d v g) (ζ : H n α ℝ) (p : RoundSphere n) :
    linearized k q v g (lift U) (lift (response k q d ζ)) p = lift U p ^ q * ζ p / v p := by
  have ha := h.admissible (hk0.trans_le hk)
  have hz := congrArg (fun w : H n α ℝ => w p) (h.response_zero hk0 hk hq hα hα' ζ)
  obtain ⟨r,e,hp⟩ := principal_exists U p (d.1 p)
  rw [ha.linearize hk q hα hα'.le hp] at hz
  simp only [HolderSpace.zero_apply,add_zero,deltaPower,hm.shift,hm.datum] at hz
  rw [ha.linearized_apply hk hm hp,second_coe,lift_coe,lift_coe]
  rw [← sub_eq_zero.mp hz]
  have hv := (ha.data p).1.trans_eq (hm.shift p)
  field_simp
  ring

end PrescribedLp.Spherical
