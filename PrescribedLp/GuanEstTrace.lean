import PrescribedLp.GuanEstCircle
import PrescribedLp.EKApplications

/-! # A priori estimates for the prescribed curvature equation at p = 1 -/

open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open ChouWang PrescribedLp.Gradient EK Trace
variable {n k : ℕ} {a M L A : ℝ} {b s : Ambient n → ℝ} {x y : Ambient n}
set_option maxHeartbeats 650000

theorem Auxiliary.speed_at_one (h : Auxiliary k 1 s b s) (hx : ‖x‖ = 1) :
    ∃ r : Fin n → ℝ, HasRadii x (radiiForm s s x) r ∧
      (∀ i, 0 < r i) ∧ b x = speed k r := by
  obtain ⟨r,hr,hp,he⟩ := h.2.2 _ hx
  rw [Real.rpow_one,mul_comm,mul_div_cancel_right₀ _ (h.2.1 _ hx).ne'] at he
  exact ⟨r,hr,hp,he.symm⟩

/-- At the maximum of the trace, σ₁ ≤ n b − Δb. -/
theorem Auxiliary.trace_at_one (h : Auxiliary k 1 s b s)
    (hk0 : 0 < k) (hk : k ≤ n) (hb : Field b a M) (hs : Smooth 4 s) :
    ∀ y, ‖y‖ = 1 → ∀ r, HasRadii y (radiiForm s s y) r → ∑ i, r i ≤ 2*n*M := by
  have hd : Smooth 4 (extend s) := fun _ hx => extend_regular hx (hs _ hx)
  have hc : Smooth 3 (extend s) := hd.lower (by norm_num)
  have he (y) (hy : ‖y‖ = 1) (r) (hr : HasRadii y (radiiForm s s y) r) :
      HasRadii y (radiiForm (extend s) (extend s) y) r := by
    refine hr.congr ?_
    intro u hu ho
    rw [radiiForm,radiiForm,extend_arc _ hy hu ho,extend_eq _ hy]
  have hF (y) (hy : ‖y‖ = 1) : ∃ r : Fin n → ℝ,
      HasRadii y (radiiForm (extend s) (extend s) y) r ∧
        (∀ i, 0 < r i) ∧ b y = speed k r := by
    obtain ⟨r,hr,hp,hb'⟩ := h.speed_at_one hy
    exact ⟨r,he y hy r hr,hp,hb'⟩
  obtain ⟨z,hz,hm⟩ := exists_max_total hc
  obtain ⟨_,e,hl⟩ := speed_laplace hk0 hk (extend_homogeneous _) hd hF hz hm (hb.smooth _ hz)
  have hΔ : -(n*M) ≤ ∑ i, second b z (e i) := by
    calc
      _ = ∑ _ : Fin n, -M := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        (abs_le.mp (hb.hess _ hz _ (e.norm_eq_one i) (mem_tang.mp (e i).prop))).1
  intro y hy r hr
  rw [← total_eq hy (extend_homogeneous _) (hc _ hy) (he y hy _ hr)]
  refine (hm y hy).trans ?_
  have hu := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hb.val _ hz))
    (Nat.cast_nonneg (α:=ℝ) n)
  unfold second at hΔ
  linarith only [hu,hΔ,hl]

theorem Auxiliary.radii_at_one (h : Auxiliary k 1 s b s)
    (hk0 : 0 < k) (hk : k ≤ n) (ha : 0 < a) (hb : Field b a M)
    (ht : ∀ y, ‖y‖ = 1 → ∀ r, HasRadii y (radiiForm s s y) r → ∑ i, r i ≤ L)
    (x) (hx : ‖x‖ = 1) (u) (hu : ‖u‖ = 1) (ho : ⟪x,u⟫ = 0) :
    radiiForm s s x u ∈ Icc (a^n / L^(n-1)) L := by
  obtain ⟨r,hr,hp,he⟩ := h.speed_at_one hx
  have hn := hk0.trans_le hk
  have hu' (i : Fin n) : r i ≤ L :=
    (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)).trans (ht _ hx r hr)
  have hl := radii_lower hk0.ne' hk hp hu' ha.le ((hb.lower _ hx).trans_eq he)
  exact ⟨(hl _).trans (hr.first_le hn hx hu ho),
    (hr.le_trace hn (fun i => (hp i).le) hu ho).trans (ht _ hx _ hr)⟩

end PrescribedLp
