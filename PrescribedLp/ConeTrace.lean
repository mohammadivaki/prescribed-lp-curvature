import PrescribedLp.ConeEquation

/-! # The trace estimate for a concave speed -/
open Set Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Trace ChouWang

variable {n k : ℕ} {F : (Fin n → ℝ) → ℝ} {a b s f : Ambient n → ℝ}
  {r w : Fin n → ℝ} {x u : Ambient n} {p γ m M L R : ℝ}

set_option maxHeartbeats 650000

theorem SpeedEquation.trace_bound (h : SpeedEquation F p b s)
    (hc : ConcaveSpeed F) (hp : 0 < p)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 4 s x)
    (hx : ‖x‖ = 1) (hmax : ∀ y, ‖y‖ = 1 → total s y ≤ total s x)
    (hb : ContDiffAt ℝ 2 b x) (hb' : 0 < b x) (hM : DataBound b M) :
    total s x ≤ coefficient n p (n*M) * s x + 2 * ‖tangential s x‖^2 / s x := by
  have h3 (y : Ambient n) (hy : ‖y‖ = 1) := (hh y hy).of_le (m:=3) (by norm_num)
  have hsp := h.positive _ hx
  obtain ⟨r, hr, hpos, he⟩ := h.equation _ hx
  obtain ⟨w,hw⟩ := hc.upper_plane hpos
  obtain ⟨e,he'⟩ := principal_frame hx ho (h3 _ hx) hr
  let d (i : Fin n) : Ambient n := e i
  have hd : Orthonormal ℝ d := e.orthonormal.comp_linearIsometry (tang x).subtypeₗᵢ
  have ht (i : Fin n) : ⟪x,d i⟫ = 0 := mem_tang.mp (e i).prop
  have hn (j : Fin n) (t : ℝ) := norm_arc hx (hd.norm_eq_one j) (ht j) t
  have hdx (i : Fin n) : radiiForm s s x (d i) = r i := principal_diagonal ho (h3 _ hx) he' i
  have hF : ContDiffAt ℝ 2 (fun y => s y ^ p * b y) x :=
    (((hh _ hx).of_le (m:=2) (by norm_num)).rpow contDiffAt_const hsp.ne').mul hb
  have hΔ := sum_second p hx ho (h3 _ hx) hb hsp hb' hr e
  have hE : -(n*M) ≤ ∑ i, second b x (e i) / b x := by
    calc
      _ = ∑ _ : Fin n, -M := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        (hM _ hx (e i) (e.norm_eq_one i) (mem_tang.mp (e i).prop)).2
  apply Trace.estimate_at_maximum hp hsp (sq_nonneg _) (Trace.mixed_bound hx ho (h3 _ hx) hM e) hE
  rw [← hΔ, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hsp _) hb')]
  refine laplace_bound (e := d) ho (hh _ hx) hF ?_ ?_ hw.nonneg ?_ ?_
  · intro j t
    obtain ⟨r',hr',_⟩ := h.equation _ (hn j t)
    unfold component
    rw [total_eq_frame (hn j t) ho (h3 _ (hn j t)) hr' (frame_orthonormal hx hd ht j t)
      (frame_tang hx hd ht j t), total_eq_frame hx ho (h3 _ hx) hr hd ht]
    exact hmax _ (hn j t)
  · simp_rw [hdx]
    exact Finset.sum_nonneg fun i _ => (hpos i).le
  · simp_rw [hdx,hw.touch,he]
  · intro j t
    exact h.upper hc hw (hn j t) ho (h3 _ (hn j t)) (frame_orthonormal hx hd ht j t)
      (frame_tang hx hd ht j t)

end PrescribedLp
