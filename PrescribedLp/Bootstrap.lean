import PrescribedLp.HolderRepresentation
import PrescribedLp.ApproximationLimit
import PrescribedLp.Round

/-! # The passage to finite differentiability in Theorem 1.1 -/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient Spherical

variable {n k ℓ : ℕ} {p q : ℝ} {γ : ℝ≥0} {u : C2 n γ}
  {f s g : Ambient n → ℝ}

theorem Gradient.HolderRegularAt.weaken {m : ℕ} {α β : ℝ} {x : Ambient n}
    (h : HolderRegularAt m β s x) (hα : 0 < α) (hab : α ≤ β) :
    HolderRegularAt m α s x := by
  obtain ⟨C,hC,V,hV,hv⟩ := h.holder
  refine ⟨h.cont,C,hC,_,inter_mem hV (ball_mem_nhds x (by norm_num : (0:ℝ) < 1/2)),?_⟩
  rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
  apply (hv _ ha _ hb).trans
  apply mul_le_mul_of_nonneg_left _ hC
  rcases dist_nonneg (x:=a) (y:=b) |>.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (hα.trans_le hab).ne',Real.zero_rpow hα.ne']
  have hd : dist a b ≤ 1 := by
    linarith [mem_ball.mp ha',mem_ball.mp hb',dist_triangle_right a b x]
  exact Real.rpow_le_rpow_of_exponent_ge he hd hab

theorem regularity_step {m : ℕ} (h : Auxiliary k q (lift u) g (lift u))
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q) (hγ : 0 < γ) (hg : Positive g)
    (hv : ClassOn (m+1) (1:ℝ≥0) (lift u)) (hg' : ClassOn (m+1) (1:ℝ≥0) g) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn (m+3) δ (lift u) := by
  intro δ hδ hδ'
  let ε : ℝ≥0 := ⟨1-δ,by linarith⟩
  have hε : 0 < ε := NNReal.coe_pos.mp (sub_pos.mpr hδ')
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min hγ hε)
  have hαγ := hα'.le.trans (min_le_left _ _)
  have he : (α:ℝ) < 1-δ := NNReal.coe_lt_coe.mpr (hα'.trans_le (min_le_right _ _))
  have hα₁ : α < (1:ℝ≥0) := NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; linarith)
  have hh := regularity_of_solution h hk0 hk hq h.2.1 hg hα hαγ hα₁ le_rfl hv hg'
  exact fun x hx => (hh x hx).weaken hδ (by rw [NNReal.coe_one]; linarith)

theorem fixed_regularity (h : Auxiliary k q (lift u) g (lift u)) (hk0 : 0 < k) (hk : k ≤ n)
    (hq : 0 < q) (hγ : 0 < γ) (hg : Positive g) (hℓ : 2 ≤ ℓ)
    (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ℓ g x) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn (ℓ+1) δ (lift u) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, ℓ = m + 2 := ⟨ℓ-2,by omega⟩
  induction m with
  | zero =>
    have hv : ClassOn (0+1) (1:ℝ≥0) (lift u) :=
      ClassOn.of_smooth (by simp) fun x hx =>
        lift_reg u (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    have hg' : ClassOn (0+1) (1:ℝ≥0) g := ClassOn.of_smooth (by simp) hd
    exact regularity_step h hk0 hk hq hγ hg hv hg'
  | succ m ih =>
    have hu := ih (by omega) (fun x hx => (hd x hx).of_le (by exact_mod_cast (show m+2 ≤ m+1+2 by omega))) (1/2)
      (by norm_num) (by norm_num)
    have hv : ClassOn (m+1+1) (1:ℝ≥0) (lift u) :=
      ClassOn.of_smooth (by simp) fun x hx => by
        exact (hu x hx).cont.of_le (by exact_mod_cast (show m+1+1+1 ≤ m+2+1 by omega))
    have hg' : ClassOn (m+1+1) (1:ℝ≥0) g :=
      ClassOn.of_smooth (by simp) fun x hx => by
        exact (hd x hx).of_le (by exact_mod_cast (show m+1+1+1 ≤ m+1+2 by omega))
    exact regularity_step h hk0 hk hq hγ hg hv hg'

theorem rootDatum_smooth {m : WithTop ℕ∞} (hk : k ≤ n) (hf : Positive f)
    (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ m f x) :
    ∀ x, ‖x‖ = 1 → ContDiffAt ℝ m (rootDatum k f) x := by
  intro x hx
  exact (contDiffAt_const.mul (hd x hx)).rpow_const_of_ne (mul_pos (choose_pos hk) (hf _ hx)).ne'

end PrescribedLp
