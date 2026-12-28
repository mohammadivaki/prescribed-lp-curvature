import PrescribedLp.GradientSpectrum
import PrescribedLp.Weights
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Topology Module Finset
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient

variable {n k : ℕ} {x : Ambient n} {s : Ambient n → ℝ}

/-- The sum of the principal minors of order k. -/
def minorSum (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
    (A.submatrix (fun i : I => i.val) (fun j : I => j.val)).det

theorem minorSum_diag (r : Fin n → ℝ) : minorSum k (Matrix.diagonal r) = elem k r := by
  refine sum_congr rfl fun I _ => ?_
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective,Matrix.det_diagonal]
  simpa only [attach_eq_univ,Function.comp_apply] using prod_attach I r

theorem minorSum_invariant {A B : Matrix (Fin n) (Fin n) ℝ}
    (hk : k ≤ n) (he : A.charpoly = B.charpoly) : minorSum k A = minorSum k B := by
  have hc : k ≤ Fintype.card (Fin n) := by simpa
  apply mul_left_cancel₀ (show (-1 : ℝ) ^ k ≠ 0 by simp)
  unfold minorSum
  rw [← A.charpoly_coeff_eq_sum_minors k hc,← B.charpoly_coeff_eq_sum_minors k hc,he]

private theorem det_deriv_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {a : ι → ℝ} {t : ℝ}
    (hA : A t = Matrix.diagonal a)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) t) :
    ∃ d : ℝ, HasDerivAt (fun z => (A z).det) d t ∧
        HasDerivAt (fun z => ∏ i, A z i i) d t := by
  classical
  let d (σ : Equiv.Perm ι) := (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
    ∑ i, (∏ j ∈ univ.erase i, A t (σ j) j) • deriv (fun z => A z (σ i) i) t
  refine ⟨∑ σ, d σ, ?_, ?_⟩
  · simp_rw [Matrix.det_apply']
    exact HasDerivAt.fun_sum fun σ _ => (HasDerivAt.fun_finsetProd
      (u := univ) (fun i _ => (hd (σ i) i).hasDerivAt)).const_mul _
  · rw [sum_eq_single (1 : Equiv.Perm ι)]
    · simpa [d] using HasDerivAt.fun_finsetProd (u := univ) fun i _ => (hd i i).hasDerivAt
    · intro σ _ hne
      have hm : ∃ j, σ j ≠ j := by
        by_contra! h
        exact hne (Equiv.Perm.ext h)
      obtain ⟨j,hj⟩ := hm
      unfold d
      apply mul_eq_zero_of_right
      refine sum_eq_zero fun i _ => ?_
      have hex : ∃ l, l ≠ i ∧ σ l ≠ l := by
        by_cases he : j = i
        · subst i
          exact ⟨σ j,hj,fun h => hj (σ.injective h)⟩
        exact ⟨j,he,hj⟩
      obtain ⟨l,hl,hl'⟩ := hex
      rw [prod_eq_zero (f := fun j => A t (σ j) j) (mem_erase.mpr ⟨hl,mem_univ _⟩)
        (show A t (σ l) l = 0 by rw [hA,Matrix.diagonal_apply_ne _ hl']),zero_smul]
    · simp

theorem minorSum_deriv {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {t : ℝ}
    (k : ℕ) (hA : A t = Matrix.diagonal a)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) t) :
    ∃ d : ℝ, HasDerivAt (fun z => minorSum k (A z)) d t ∧
        HasDerivAt (fun z => elem k (fun i => A z i i)) d t := by
  classical
  have he (I : Finset (Fin n)) :
      ∃ d : ℝ, HasDerivAt (fun z => ((A z).submatrix
        (fun i : I => i.val) (fun j : I => j.val)).det) d t ∧
        HasDerivAt (fun z => ∏ i ∈ I, A z i i) d t := by
    obtain ⟨d,h₁,h₂⟩ := det_deriv_diagonal
      (A := fun z => (A z).submatrix (fun i : I => i.val) (fun j : I => j.val))
      (a := a ∘ Subtype.val) (t := t)
      (by rw [hA, Matrix.submatrix_diagonal _ _ Subtype.val_injective])
      (fun i j => hd i.val j.val)
    refine ⟨d,h₁,h₂.congr_of_eventuallyEq (.of_forall fun z => ?_)⟩
    simpa only [attach_eq_univ,Matrix.submatrix_apply] using (prod_attach I (fun i => A z i i)).symm
  choose d h₁ h₂ using he
  exact ⟨∑ I ∈ (univ : Finset (Fin n)).powersetCard k, d I,
    HasDerivAt.fun_sum fun I _ => h₁ I, HasDerivAt.fun_sum fun I _ => h₂ I⟩

/-- Curvature in a local orthonormal frame. -/
def matrixCurvature (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :=
  minorSum (n-k) A / minorSum n A

theorem matrixCurvature_diag {r : Fin n → ℝ} (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    matrixCurvature k (Matrix.diagonal r) = curvature k r := by
  rw [matrixCurvature,minorSum_diag,minorSum_diag,curvature_quotient hk hr]

/-- The diagonal differential formula does not require simple eigenvalues. -/
theorem matrixCurvature_deriv {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {r w : Fin n → ℝ} {t : ℝ} (hk : k ≤ n)
    (hr : ∀ i, 0 < r i) (hA : A t = Matrix.diagonal r)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) t)
    (hw : ∀ i, HasDerivAt (fun z => A z i i) (w i) t) :
    HasDerivAt (fun z => matrixCurvature k (A z))
      (-curvature k r * ∑ i, logWeight k r i * w i) t := by
  let a (z : ℝ) (i : Fin n) := A z i i
  have hat : a t = r := by ext i; simp [a,hA]
  have hpos : ∀ᶠ z in 𝓝 t, ∀ i, 0 < a z i := by
    refine eventually_all.mpr fun i => (hw i).continuousAt.eventually (lt_mem_nhds ?_)
    simpa [hA] using hr i
  obtain ⟨d,h₁,h₂⟩ := minorSum_deriv (n-k) hA hd
  obtain ⟨d',h₃,h₄⟩ := minorSum_deriv n hA hd
  have ne := (elem_pos (k := n) le_rfl hr).ne'
  have dd := h₂.fun_div h₄ (by change elem n (a t) ≠ 0; rwa [hat])
  have dd' := dd.congr_of_eventuallyEq (f₁ := fun z => curvature k (a z))
    (hpos.mono fun _ h => curvature_quotient hk h)
  have hc := curvature_deriv (a := a) k hk (by rwa [hat]) hw
  have he := dd'.unique hc
  change (d * elem n (a t) - elem (n - k) (a t) * d') / elem n (a t) ^ 2 = _ at he
  rw [hat] at he
  apply (h₁.fun_div h₃ (by rw [hA,minorSum_diag]; exact ne)).congr_deriv
  rw [hA,minorSum_diag,minorSum_diag]
  exact he

def frameMatrix (s : Ambient n → ℝ) (x : Ambient n) (e : Fin n → Ambient n) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪radii s x (e j),e i⟫

theorem frameMatrix_toMatrix (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (e : OrthonormalBasis (Fin n) ℝ (tang x)) :
    frameMatrix s x (fun i => (e i).val) =
      LinearMap.toMatrix e.toBasis e.toBasis (tangentMap ho hh) := by
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,real_inner_comm]
  rfl

theorem frameMatrix_diag (e : OrthonormalBasis (Fin n) ℝ (tang x)) {r : Fin n → ℝ}
    (he : ∀ i, radii s x (e i) = r i • (e i : Ambient n)) :
    frameMatrix s x (fun i => (e i).val) = Matrix.diagonal r := by
  ext i j
  change ⟪radii s x (e j),(e i : Ambient n)⟫ = _
  rw [he,real_inner_smul_left,← Submodule.coe_inner (tang x),e.inner_eq_ite,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst i; simp
  simp [h, Ne.symm h]

theorem matrixCurvature_in_frame {r : Fin n → ℝ}
    (hk : k ≤ n) (hx : ‖x‖ = 1)
    (ho : ∀ (t : ℝ), 0 < t → ∀ y, s (t • y) = t * s y)
    (hh : ContDiffAt ℝ 3 s x) (hR : HasRadii x (radiiForm s s x) r)
    (hr : ∀ i, 0 < r i) {e : Fin n → Ambient n}
    (ht : ∀ i, ⟪x,e i⟫ = 0) (he : Orthonormal ℝ e) :
    matrixCurvature k (frameMatrix s x e) = curvature k r := by
  let v : Fin n → tang x := fun i => ⟨e i,mem_tang.mpr (ht i)⟩
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j =>
    orthonormal_iff_ite.mp he i j
  have hd : Fintype.card (Fin n) = finrank ℝ (tang x) := by
    rw [Fintype.card_fin,tang_dim hx]
  let b := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  have hb : (fun i => (b i).val) = e := by
    funext i
    unfold b
    rw [OrthonormalBasis.coe_mk]
  obtain ⟨p,hp⟩ := principal_frame hx ho hh hR
  have hc : (frameMatrix s x e).charpoly = (Matrix.diagonal r).charpoly := by
    rw [← hb,← frameMatrix_diag p hp,
      frameMatrix_toMatrix ho hh,frameMatrix_toMatrix ho hh,LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_toMatrix]
  rw [← matrixCurvature_diag hk hr]
  unfold matrixCurvature
  rw [minorSum_invariant (Nat.sub_le n k) hc,minorSum_invariant le_rfl hc]

end PrescribedLp.Gradient

