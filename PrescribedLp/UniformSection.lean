import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-! # Differentiable families of continuous fields on a compact set -/

open Filter Metric Set Topology
open scoped ContDiff
noncomputable section
namespace PrescribedLp.Spherical

variable {E Y Z K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace K] [CompactSpace K] {z : Z} {x : E} {m : ℕ}

def dRight (f : Z × E → Y) (u : Z × E) := fderiv ℝ (fun y => f (u.1,y)) u.2

theorem dRight_regular {f : Z × E → Y} (h : ContDiffAt ℝ (m+1) f (z,x)) :
    ContDiffAt ℝ m (dRight f) (z,x) := by
  let G (u : Z × E) (y : E) := f (u.1,y)
  have hc : ContDiffAt ℝ (m+1) (Function.uncurry G) ((z,x),x) := by
    exact h.comp (f:=fun a : (Z × E) × E => (a.1.1,a.2)) _
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f:=G) (g:=Prod.snd) hc contDiffAt_snd le_rfl

def sectionMap (j : C(K,E)) (z : Z) := (ContinuousMap.const K z).prodMk j

theorem section_smooth (j : C(K,E)) :
    ContDiff ℝ m (sectionMap (Z:=Z) j) := by
  let L : C(K,Z) × C(K,E) →L[ℝ] C(K,Z × E) :=
    { toFun := fun a => a.1.prodMk a.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := ContinuousMap.continuous_prodMk }
  exact L.contDiff.comp ((ContinuousLinearMap.const ℝ K).contDiff.prodMk (contDiff_const (c:=j)))

theorem uniform_section (j : C(K,E)) {f : Z × E → Y} {a : Z → C(K,Y)}
    (hf : ∀ t, ContDiffAt ℝ m f (z,j t))
    (ha : ∀ᶠ u in 𝓝 z, ∀ t, a u t = f (u,j t)) :
    ContDiffAt ℝ m a z := by
  let U := interior {y | ContDiffAt ℝ m f y}
  have hm (t : K) : sectionMap j z t ∈ U :=
    mem_interior_iff_mem_nhds.mpr ((hf t).eventually (by simp))
  have hd : ContDiffOn ℝ m f U := fun _ hy =>
    (show ContDiffAt ℝ m f _ from interior_subset hy).contDiffWithinAt
  have hc := (ContinuousMap.contDiffAt_mkD_comp (𝕜:=ℝ) (g:=sectionMap j z) m
    isOpen_interior hd hm 0).comp z (section_smooth j).contDiffAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [ha] with u hu
  change a u = ContinuousMap.mkD (fun t => f (u,j t)) 0
  rw [← show (a u : K → Y) = (fun t => f (u,j t)) from funext hu]
  ext t : 1
  exact (ContinuousMap.mkD_apply_of_continuous (a u).continuous).symm

end PrescribedLp.Spherical
