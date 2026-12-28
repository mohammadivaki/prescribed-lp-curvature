import PrescribedLp.HomotopyBounds
import PrescribedLp.SpectrumTrace

/-! # Closedness of the equation under approximation of the datum -/

open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section
namespace PrescribedLp

open Trace

variable {n k : ℕ} {p A : ℝ} {f s v : Ambient n → ℝ} {x u : Ambient n}
  {a b : Fin n → ℝ}

/-- The ordered eigenvalues are Lipschitz in the quadratic form. -/
theorem HasRadii.dist_le (ha : HasRadii x (radiiForm s s x) a)
    (hb : HasRadii x (radiiForm v v x) b) {δ : ℝ}
    (h : ∀ u, ‖u‖ = 1 → ⟪x,u⟫ = 0 →
      |radiiForm s s x u - radiiForm v v x u| ≤ δ) (i : Fin n) :
    dist (a i) (b i) ≤ δ := by
  have he := ha.mono (hb.translate (fun y => v y + δ)) (by
    intro w hw htw
    have hu := (abs_le.mp (h w hw htw)).2
    unfold radiiForm at *
    linarith only [hu]) i
  have he' := hb.mono (ha.translate (fun y => s y + δ)) (by
    intro w hw htw
    have hu := (abs_le.mp (h w hw htw)).1
    unfold radiiForm at *
    linarith only [hu]) i
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith only [he'],by linarith only [he]⟩

theorem HasRadii.lower (hr : HasRadii x (radiiForm s s x) a) (hx : ‖x‖ = 1)
    (he : Estimates s A) (i : Fin n) : 1/A ≤ a i :=
  (HasRadii.const hx (1/A)).mono hr (fun u hu ho => ((he _ hx).2.2.2 u hu ho).1) i

theorem HasRadii.upper (hr : HasRadii x (radiiForm s s x) a) (hx : ‖x‖ = 1)
    (he : Estimates s A) (i : Fin n) : a i ≤ A :=
  hr.mono (HasRadii.const hx A) (fun u hu ho => ((he _ hx).2.2.2 u hu ho).2.1) i

theorem curvature_tendsto {r : ℕ → Fin n → ℝ} (k : ℕ) (ha : ∀ i, 0 < a i)
    (hr : ∀ i, Tendsto (fun j => r j i) atTop (𝓝 (a i))) :
    Tendsto (fun j => curvature k (r j)) atTop (𝓝 (curvature k a)) := by
  unfold curvature elem
  exact tendsto_finsetSum _ (fun I _ => tendsto_finsetProd I
    (fun i _ => (hr i).inv₀ (ha i).ne'))

/-- Only pointwise convergence of the two-jets is needed once the limiting
support function is known to be twice continuously differentiable. -/
def JetLimit (S : ℕ → Ambient n → ℝ) (s : Ambient n → ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 →
    Tendsto (fun j => S j x) atTop (𝓝 (s x)) ∧
    Tendsto (fun j => fderiv ℝ (S j) x) atTop (𝓝 (fderiv ℝ s x)) ∧
    Tendsto (fun j => ‖fderiv ℝ (fderiv ℝ (S j)) x - fderiv ℝ (fderiv ℝ s) x‖) atTop (𝓝 0)

variable {S F : ℕ → Ambient n → ℝ}

theorem radiiForm_bound (hs : ContDiffAt ℝ 2 s x) (hv : ContDiffAt ℝ 2 v x)
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    |radiiForm s s x u - radiiForm v v x u| ≤
      ‖fderiv ℝ (fderiv ℝ s) x - fderiv ℝ (fderiv ℝ v) x‖ +
      dist (fderiv ℝ s x) (fderiv ℝ v x) + dist (s x) (v x) := by
  let L := fderiv ℝ s x - fderiv ℝ v x
  let B := fderiv ℝ (fderiv ℝ s) x - fderiv ℝ (fderiv ℝ v) x
  have hL : |L x| ≤ ‖L‖ := by simpa [Real.norm_eq_abs, hx] using L.le_opNorm x
  have hB : |B u u| ≤ ‖B‖ := by
    have h₁ := (B u).le_opNorm u
    have h₂ := B.le_opNorm u
    rw [hu, mul_one, Real.norm_eq_abs] at h₁
    rw [hu, mul_one] at h₂
    exact h₁.trans h₂
  have hd : radiiForm s s x u - radiiForm v v x u = B u u - L x + (s x - v x) := by
    simp only [radiiForm, arc_second hs, arc_second hv, dir_pair hs, dir_pair hv]
    simp [dir, B, L]
    ring
  rw [hd, Real.dist_eq]
  simp only [dist_eq_norm]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hB hL)) le_rfl)

theorem JetLimit.radii {r : ℕ → Fin n → ℝ} (h : JetLimit S s) (hx : ‖x‖ = 1)
    (hs : ContDiffAt ℝ 2 s x) (hS : ∀ j, ContDiffAt ℝ 2 (S j) x)
    (hr : ∀ j, HasRadii x (radiiForm (S j) (S j) x) (r j))
    (ha : HasRadii x (radiiForm s s x) a) (i : Fin n) :
    Tendsto (fun j => r j i) atTop (𝓝 (a i)) := by
  obtain ⟨h₀,h₁,h₂⟩ := h x hx
  have H := (h₂.add (h₁.dist (tendsto_const_nhds (x := fderiv ℝ s x)))).add
    (h₀.dist (tendsto_const_nhds (x := s x)))
  simp only [dist_self,add_zero] at H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [H.eventually (gt_mem_nhds hε)] with j hj
  exact ((hr j).dist_le ha (fun _ hu _ => radiiForm_bound (hS j) hs hx hu) i).trans_lt hj

/-- The uniform lower bounds in Proposition 2.3 prevent loss of strict
convexity. Each curvature in (1.1) passes to the limit. -/
theorem prescribed_limit (hA : 0 < A) (he : ∀ j, Estimates (S j) A)
    (h : ∀ j, Prescribed k p (F j) (S j))
    (hF : ∀ x, ‖x‖ = 1 → Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hS : ∀ j x, ‖x‖ = 1 → ContDiffAt ℝ 2 (S j) x)
    (hs : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 s x) (hlim : JetLimit S s) :
    Prescribed k p f s := by
  have hp : Positive s := fun x hx => (one_div_pos.mpr hA).trans_le
    (ge_of_tendsto (hlim x hx).1 (Eventually.of_forall fun j => (he j x hx).1))
  refine ⟨regular_of_contDiffAt hs, hp, ?_, ?_⟩
  · intro x hx
    apply tendsto_nhds_unique (hlim (-x) (by rwa [norm_neg])).1
    exact (hlim x hx).1.congr' (Eventually.of_forall fun j => ((h j).2.2.1 x hx).symm)
  intro x hx
  let z : RoundSphere n := ⟨x,by simp [hx]⟩
  obtain ⟨a,ha,_⟩ := hasRadii_trace (p := z) (hs x hx)
  let b := fun i => a i + (s x - (0 : Ambient n → ℝ) x)
  have hb : HasRadii x (radiiForm s s x) b := ha.translate s
  choose r hr _ hEq using fun j => (h j).2.2.2 _ hx
  have hl := hlim.radii hx (hs x hx) (fun j => hS j x hx) hr hb
  have hpos (i : Fin n) : 0 < b i := (one_div_pos.mpr hA).trans_le
    (ge_of_tendsto (hl i) (Eventually.of_forall fun j => (hr j).lower hx (he j) i))
  refine ⟨b,hb,hpos,?_⟩
  have H := ((hF x hx).mul ((hlim x hx).1.rpow_const (p := p-1) (Or.inl (hp x hx).ne'))).mul
    (curvature_tendsto k hpos hl)
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
    (hEq j).symm))
