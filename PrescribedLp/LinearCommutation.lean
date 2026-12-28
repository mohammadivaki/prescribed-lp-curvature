import PrescribedLp.HolderAlgebra

/-! # The differentiated equation for a linear operator -/
open Metric Set Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp.Spherical
open PrescribedLp.Gradient PrescribedLp.Trace
variable {n m k : ℕ} {α β : ℝ≥0} {x : Ambient n} {u f s g v b : Ambient n → ℝ}
    {a : Ambient n → EK.Mat n} {q δ : ℝ}
set_option maxHeartbeats 650000


def principalPart (a : Ambient n → EK.Mat n) (u : Ambient n → ℝ) (x : Ambient n) :=
  ∑ i, ∑ j, a x i j * dir (axis i) (dir (axis j) u) x

theorem principalPart_eq (hu : ContDiffAt ℝ 2 u x) :
    principalPart a u x = contract (a x) (fderiv ℝ (fderiv ℝ u) x) := by
  simp only [principalPart,contract,dir_pair hu]

theorem dir_sum {ι : Type} [Fintype ι] {F : ι → Ambient n → ℝ}
    (h : ∀ i, DifferentiableAt ℝ (F i) x) (v : Ambient n) :
    dir v (fun z => ∑ i, F i z) x = ∑ i, dir v (F i) x := by
  unfold dir
  rw [fderiv_fun_sum (A:=F) (fun i _ => h i)]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ v) _ _

theorem commute_third (hu : ContDiffAt ℝ 3 u x) (v y z : Ambient n) :
    dir v (dir y (dir z u)) x = dir y (dir z (dir v u)) x := by
  have he : dir v (dir z u) =ᶠ[𝓝 x] dir z (dir v u) :=
    (hu.eventually (by norm_num)).mono fun _ hz => dir_comm (hz.of_le (by norm_num)) v z
  rw [dir_comm (dir_reg hu (by norm_num) _) v y,dir_congr he y]

def commutator (a : Ambient n → EK.Mat n) (u : Ambient n → ℝ) (v x : Ambient n) :=
  ∑ i, ∑ j, dir v (fun z => a z i j) x * dir (axis i) (dir (axis j) u) x

theorem differentiated (hu : ContDiffAt ℝ 3 u x)
    (ha : ∀ i j, DifferentiableAt ℝ (fun z => a z i j) x) (v : Ambient n) :
    principalPart a (dir v u) x = dir v (principalPart a u) x - commutator a u v x := by
  let G (i j : Idx n) := dir (axis i) (dir (axis j) u)
  have hg (i j) : DifferentiableAt ℝ (G i j) x :=
    (dir_reg (dir_reg hu (a:=2) le_rfl _) (a:=1) le_rfl _).differentiableAt one_ne_zero
  let F (i j : Idx n) (z : Ambient n) := a z i j * G i j z
  have hf i j : DifferentiableAt ℝ (F i j) x := (ha i j).mul (hg i j)
  have h₁ i : DifferentiableAt ℝ (fun z => ∑ j, F i j z) x :=
    DifferentiableAt.fun_sum (fun j _ => hf i j)
  rw [eq_sub_iff_add_eq]
  unfold principalPart commutator
  rw [dir_sum (F:=fun i z => ∑ j, F i j z) h₁,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dir_sum (hf i),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← commute_third hu]
  change a x i j * dir v (G i j) x + dir v (fun z => a z i j) x * G i j x =
    fderiv ℝ (fun z => a z i j * G i j z) x v
  rw [fderiv_fun_mul (ha i j) (hg i j)]
  simp only [dir,add_apply,smul_apply,smul_eq_mul]
  ring

theorem commutator_holder (hδ : 0 < δ) (hδ' : δ ≤ 1) (hu : ContDiffAt ℝ (m+3) u x)
    (ha : ∀ i j, HolderRegularAt (m+1) δ (fun z => a z i j) x) (v : Ambient n) :
    HolderRegularAt m δ (commutator a u v) x := by
  let F (i j : Idx n) (y : Ambient n) :=
    dir v (fun z => a z i j) y * dir (axis i) (dir (axis j) u) y
  apply holder_sum hδ hδ' Finset.univ (U:=fun i y => ∑ j, F i j y)
  intro i
  apply holder_sum hδ hδ' Finset.univ (U:=F i)
  intro j
  have hh : ContDiffAt ℝ (m+1) (dir (axis i) (dir (axis j) u)) x :=
    dir_reg (dir_reg hu (a:=m+2) (by rw [add_assoc]; norm_num) _) (by rw [add_assoc]; norm_num) _
  exact holder_mul hδ hδ' (dir_holder hδ hδ' (ha i j) v) (HolderRegularAt.of_contDiff hδ' hh)

end PrescribedLp.Spherical
