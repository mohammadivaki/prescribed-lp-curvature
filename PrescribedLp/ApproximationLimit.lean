import PrescribedLp.EKApplications

/-! # Passage from smooth data to C² data in Theorem 1.1 -/

open Metric Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp

open PrescribedLp.Approximation PrescribedLp.Gradient Trace EK

variable {n k : ℕ} {p : ℝ} {f : Ambient n → ℝ}

/-- It suffices to solve the equation for positive, even, smooth data. -/
def SmoothSolvability (n k : ℕ) (p : ℝ) : Prop :=
  ∀ g : Ambient n → ℝ, Positive g → SymmetricData g → ContDiff ℝ ∞ g →
    ∃ s, Prescribed k p g s ∧ Smooth 4 s

/-- Proposition 2.3 and the Evans–Krylov estimate are uniform along the
approximating sequence. In particular the limiting support function has
positive principal radii. -/
theorem existence_by_approximation (hk0 : 0 < k) (hk : k ≤ n)
    (hp : 1 < p) (hpk : p < k + 1)
    (hf : Positive f) (he : SymmetricData f)
    (hd : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 f x)
    (hsolve : SmoothSolvability n k p) :
    ∃ s γ, Prescribed k p f s ∧ 0 < γ ∧ γ < 1 ∧
      ∀ x, ‖x‖ = 1 → HolderRegularAt 2 γ s x := by
  obtain ⟨F,hF,hlim,m,M,hm,hM,hdata⟩ := smooth_sequence hd hf he
  choose S hS hS₄ using fun j => hsolve (F j) (hF j).1 (hF j).2.1 (hF j).2.2
  obtain ⟨A,hA,hest⟩ := proposition_2_3_uniform hk0 hk hp hpk hm hM
  have hc (j) : Smooth 3 (F j) := fun _ _ => (hF j).2.2.contDiffAt.of_le (by simp)
  have hc' (j) := (hc j).lower (l:=2) (by norm_num)
  have hB (j) := hest _ _ (hdata j) (hc' j) (hS₄ j) (hS j)
  obtain ⟨γ,C,hγ,hγ',hC,hh⟩ := holder_prescribed hk0 hk p hm hM hA
  obtain ⟨s,w,hw,hs,hjet⟩ := annulus_selection (S:=S) hC.le hγ
    (fun j => (field_solution hA (hB j) ((hS₄ j).lower (by norm_num))).toBounds)
    (fun j => hh (hdata j) (hc j) (hS₄ j) (hS j) (hB j))
  have hsol (j) := extend_prescribed (hS (w j))
  have hreg (j) : Smooth 4 (extend (S (w j))) :=
    fun x hx => extend_regular hx (hS₄ (w j) x hx)
  refine ⟨s,γ,prescribed_limit (F:=F ∘ w) hA ?_ hsol
    (fun x hx => (hlim x hx).comp hw.tendsto_atTop)
    (fun j => (hreg j).lower (by norm_num)) (fun _ hx => (hs _ (mem_inside hx)).cont) hjet,
    hγ,hγ',fun _ hx => hs _ (mem_inside hx)⟩
  exact fun j => hest _ _ (hdata (w j)) (hc' (w j)) (hreg j) (hsol j)

end PrescribedLp
