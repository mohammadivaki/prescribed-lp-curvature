import PrescribedLp.Interpolation

/-! # The bound for the gradient in terms of the maximum of Δs -/
open Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace PrescribedLp
open ChouWang PrescribedLp.Gradient Trace

variable {n k : ℕ} {x u : Ambient n} {s v f : Ambient n → ℝ}
  {q a b d D S C V M : ℝ}

set_option maxHeartbeats 650000

theorem Auxiliary.gradient_interpolation (h : Auxiliary k q v f s)
    (hn : 0 < n) (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 3 s y)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → lap s y ≤ lap s x)
    (hb : 0 ≤ b) (hv : ∀ y, ‖y‖ = 1 → v y ≤ b) (hS : ∀ y, ‖y‖ = 1 → s y ≤ S) :
    ∃ G, G^2 ≤ 4*S*(lap s x + (n+1)*b) ∧
      ∀ y, ‖y‖ = 1 → ∀ w, ‖w‖ = 1 → ⟪y,w⟫ = 0 → |first s y w| ≤ G := by
  let T := lap s x + (n+1)*b
  have hpos := (h.2.1 _ hx).trans_le (hS _ hx)
  have hT : b ≤ T := by
    obtain ⟨r, hr, hp, _⟩ := h.2.2 x hx
    have hu := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hp i).le)
    rw [← lap_eq_sum hx ho (hs _ hx) hr] at hu
    unfold T
    linarith only [hu,mul_le_mul_of_nonneg_left (hv x hx) (Nat.cast_nonneg (α:=ℝ) n)]
  have he (y) (hy : ‖y‖ = 1) (w) (hw : ‖w‖ = 1) (hyw : ⟪y,w⟫ = 0) :
      |second s y w| ≤ T := by
    obtain ⟨r, hr, hp, _⟩ := h.2.2 y hy
    have hl := (hp _).trans_le (hr.first_le hn hy hw hyw)
    have hu := hr.le_trace hn (fun i => (hp i).le) hw hyw
    rw [← lap_eq_sum hy ho (hs _ hy) hr] at hu
    change 0 < second s y w + v y at hl
    change second s y w + v y ≤ _ at hu
    refine abs_le.mpr ⟨by linarith only [hl,hv y hy,hT],?_⟩
    unfold T
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [hu,hmax _ hy,hb,mul_le_mul_of_nonneg_left (hv y hy) (sub_nonneg.mpr hn')]
  have hT' := hb.trans hT
  refine ⟨Real.sqrt (4*S*T),(Real.sq_sqrt (by positivity)).le,fun y hy w hw hyw => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact sphere_interpolation (fun z hz => (hs _ hz).of_le (by norm_num)) hpos hT'
    (fun z hz => (abs_of_pos (h.2.1 _ hz)).le.trans (hS _ hz)) he hy hw hyw

theorem Trace.absorb_gradient {G T D : ℝ} (hS : 0 < S)
    (hg : G^2 ≤ 4*S*(T+D)) (ht : T ≤ a + 2*C*G) :
    T ≤ 2*a + D + 16*C^2*S := by
  apply le_of_mul_le_mul_left _ hS
  linarith only [hg,sq_nonneg (G-8*C*S),mul_le_mul_of_nonneg_left ht hS.le]

/-- A trace bound also bounds the gradient by interpolation. -/
theorem Auxiliary.first_from_trace (h : Auxiliary k q v f s)
    (hn : 0 < n) (hs : ∀ y, ‖y‖ = 1 → ContDiffAt ℝ 2 s y)
    (hb : 0 ≤ b) (hv : ∀ y, ‖y‖ = 1 → v y ∈ Set.Icc a b) (ha : 0 < a)
    (hS : ∀ y, ‖y‖ = 1 → s y ≤ S) (hM : 0 < M)
    (ht : ∀ y, ‖y‖ = 1 → ∀ r, HasRadii y (radiiForm s v y) r → ∑ i, r i ≤ M)
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x,u⟫ = 0) :
    |first s x u| ≤ S + b + M := by
  have hpos := (h.2.1 _ hx).trans_le (hS _ hx)
  have he (y) (hy : ‖y‖ = 1) (w) (hw : ‖w‖ = 1) (hyw : ⟪y,w⟫ = 0) :
      |second s y w| ≤ b + M := by
    obtain ⟨r, hr, hp, _⟩ := h.2.2 y hy
    have hl := (hp _).trans_le (hr.first_le hn hy hw hyw)
    have hu := (hr.le_trace hn (fun i => (hp i).le) hw hyw).trans (ht _ hy r hr)
    change 0 < second s y w + v y at hl
    change second s y w + v y ≤ M at hu
    exact abs_le.mpr ⟨by linarith only [hl,(hv y hy).2,hM],
      by linarith only [hu,(hv y hy).1,ha,hb]⟩
  have hg := sphere_interpolation hs hpos (add_nonneg hb hM.le)
    (fun z hz => (abs_of_pos (h.2.1 _ hz)).le.trans (hS _ hz)) he hx hu hxu
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hg,sq_nonneg (S - (b+M))]

end PrescribedLp
