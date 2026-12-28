import PrescribedLp.TraceEstimate
import PrescribedLp.ConeDiagonal

/-! # The general equation in Remark 2.4

Here `p` denotes the exponent of the support function on the right hand side,
namely `(p-1)/k` in the notation of (1.1).
-/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000

/-- An even, strictly convex support function with prescribed speed. -/
structure SpeedEquation (F : (Fin n → ℝ) → ℝ) (p : ℝ) (b s : Ambient n → ℝ) : Prop where
  regular : Regular s
  positive : Positive s
  even : SymmetricData s
  equation : ∀ x, ‖x‖ = 1 → ∃ r, HasRadii x (radiiForm s s x) r ∧
    r ∈ positiveCone n ∧ F r = s x ^ p * b x

theorem Prescribed.to_speed_equation (h : Prescribed k p f s) (hk0 : 0 < k)
    (hk : k ≤ n) (hf : Positive f) :
    SpeedEquation (speed k) ((p-1)/k) (rootDatum k f) s := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x hx
  obtain ⟨r,hr,hp,he⟩ := h.2.2.2 x hx
  exact ⟨r,hr,hp,(rhs_eq hk0 hk (h.2.1 _ hx) (hf _ hx) hp he).symm⟩

theorem SpeedEquation.upper (h : SpeedEquation F p b s) (hc : ConcaveSpeed F)
    (hw : UpperPlane F r w) (hx : ‖x‖ = 1)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ContDiffAt ℝ 3 s x) {e : Fin n → Ambient n}
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪x,e i⟫ = 0) :
    s x ^ p * b x ≤ ∑ i, w i * radiiForm s s x (e i) := by
  obtain ⟨a,hr,hp,heq⟩ := h.equation x hx
  rw [← heq]
  obtain ⟨d,hd⟩ := principal_frame hx ho hs hr
  refine hw.diagonal hc hp (fun i j => ⟪(d j : Ambient n),e i⟫)
    (fun i => ?_) (fun j => ?_) _ (fun i => diagonal ho hs hd _)
  · rw [parseval_tangent d (mem_tang.mpr (ht i)), he.norm_eq_one, one_pow]
  · rw [parseval_frame hx he ht (d j).prop, Submodule.norm_coe, d.norm_eq_one, one_pow]

theorem SpeedEquation.height (h : SpeedEquation F p b s) (hc : ConcaveSpeed F)
    {y : Ambient n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hmin : ∀ z, ‖z‖ = 1 → s x ≤ s z) (hmax : ∀ z, ‖z‖ = 1 → s z ≤ s y) :
    s x ^ (1-p) ≤ b x ∧ b y ≤ s y ^ (1-p) := by
  have hx' := h.positive _ hx
  have hy' := h.positive _ hy
  obtain ⟨a,ha,hpa,hea⟩ := h.equation _ hx
  obtain ⟨c,hc',hpc,hec⟩ := h.equation _ hy
  have h₁ := hc.mono (fun _ => hx') hpa (le_radii_at_min hx h.regular ha hmin)
  have h₂ := hc.mono hpc (fun _ => hy') (radii_le_at_max hy h.regular hc' hmax)
  rw [hc.constant hx',hea] at h₁
  rw [hc.constant hy',hec] at h₂
  rw [Real.rpow_sub hx',Real.rpow_sub hy',Real.rpow_one,Real.rpow_one,
    div_le_iff₀ (Real.rpow_pos_of_pos hx' _),le_div_iff₀ (Real.rpow_pos_of_pos hy' _),
    mul_comm (b x),mul_comm (b y)]
  exact ⟨h₁,h₂⟩

theorem SpeedEquation.radiusBounds (h : SpeedEquation F p b s) (hn : 0 < n)
    (htr : ∀ x, ‖x‖ = 1 → ∀ r, HasRadii x (radiiForm s s x) r → ∑ i, r i ≤ L) :
    RadiusBounds s L := by
  intro x u hx hu hxu
  obtain ⟨r, hr, hpos, -⟩ := h.equation x hx
  exact ⟨h.regular.2 x u hx hu hxu, (hpos _).le.trans (hr.first_le hn hx hu hxu),
    (hr.le_trace hn (fun i => (hpos i).le) hu hxu).trans (htr x hx r hr)⟩

end PrescribedLp
