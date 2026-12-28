import PrescribedLp.UniformRoot
import PrescribedLp.UniformHigher

/-! # Uniform estimates for the auxiliary problem (3.2) -/
open Filter Metric Topology Set
open scoped NNReal ContDiff
noncomputable section

namespace PrescribedLp.Uniform

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : E} {M : ℝ} {m : ℕ}
open PrescribedLp.Gradient Spherical
variable {n : ℕ} {α β : ℝ≥0} {δ : ℝ}

set_option maxHeartbeats 650000
open TauCeti
variable {k : ℕ} {q : ℝ} {V G : Ambient n → Seq ℝ}
  {S : ℕ → Ambient n → ℝ}
open EK Trace
open scoped RealInnerProductSpace
variable {f s : Ambient n → ℝ} {a b A : ℝ} {r : ℕ}
variable {F : ℕ → Ambient n → ℝ} {p : ℝ} {ℓ : ℕ}
variable {v g : Ambient n → ℝ} {D : ℕ → Ambient n → ℝ}

theorem shift_estimates {v v' : Ambient n → ℝ} (h : AuxiliaryEstimates v s A)
    (he : ∀ x, ‖x‖ = 1 → v x = v' x) : AuxiliaryEstimates v' s A := by
  intro x hx
  simpa only [radiiForm,he x hx] using h x hx

theorem on_sphere (h : ∀ j, SphereBound r (S j) M) (j : ℕ) (x : Ambient n) (hx : ‖x‖ = 1) :
    S j x = slice (bundle S) (idx j) x :=
  (SphereBound.bundle_eq h (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) j).symm

theorem Datum.range (h : Datum 2 f a M) (x : Ambient n) (hx : ‖x‖ = 1) :
    f x ∈ Icc a M := ⟨h.lower_bound x hx,(le_abs_self _).trans (h.val hx)⟩

theorem uniform_auxiliary (n : ℕ)
    (ha : 0 < a) (hM : 0 < M) :
    ∃ A, 0 < A ∧ ∀ k, 0 < k → k ≤ n → ∀ q : ℝ, 1 < q → ∀ v g s : Ambient n → ℝ, Datum 2 v a M → Datum 2 g a M →
      Smooth 4 s → Auxiliary k q v g s → AuxiliaryEstimates v s A := by
  obtain ⟨A,hA,hest⟩ := raw_uniform_auxiliary n ha hM
  exact ⟨A,hA,fun k hk0 hk q hq v g s hv hg =>
    hest k hk0 hk q hq _ _ _ (hv.raw hv.lower_bound) (hg.raw hg.lower_bound)⟩

theorem auxiliary_family (hk0 : 0 < k) (hk : k ≤ n) (hq : 1 < q)
    (ha : 0 < a) (hM : 0 < M) (hv : ∀ j, Datum 2 (D j) a M) (hg : ∀ j, Datum 2 (F j) a M)
    (hr : ∀ j, Ray (S j)) (hd : ∀ j, Smooth 4 (S j))
    (hs : ∀ j, Auxiliary k q (D j) (F j) (S j)) :
    Family k q (bundle D) (bundle F) S := by
  obtain ⟨A,hA,hest⟩ := uniform_auxiliary n ha hM
  have hD (j) := (hv j).toSphereBound
  have hF (j) := (hg j).toSphereBound
  have hsol (j) := (hs j).change_data (on_sphere hD j) (on_sphere hF j)
  have he (j) := shift_estimates (hest k hk0 hk q hq _ _ _ (hv j) (hg j) (hd j) (hs j))
    (on_sphere hD j)
  have hM' : 0 < 2*M := by positivity
  refine ⟨hk0,hk,hq,SphereBound.family_class hD,SphereBound.family_class hF,
    fun i => (hd i).lower (by norm_num),hr,hsol,
    ⟨a,2*M,A,ha,hM',hA,fun j => ⟨Datum.component hv j,Datum.component hg j,he j⟩⟩,?_⟩
  intro φ v g hv₀ hv' hg'
  obtain ⟨s,w,γ,hw,hγ,hγ',hc,_,h⟩ := auxiliary_selection hk0 hk ha hM' hA
    (fun i => Datum.component hv (φ i)) (fun i => Datum.component hg (φ i))
    (fun i => hd (φ i)) (fun i => hsol (φ i)) (fun i => he (φ i))
  exact ⟨s,γ,hγ,hγ',hc,h v g hv₀ (fun x hx => (hv' x hx).comp hw.tendsto_atTop)
    (fun x hx => (hg' x hx).comp hw.tendsto_atTop)⟩

end PrescribedLp.Uniform
