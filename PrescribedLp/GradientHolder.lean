import PrescribedLp.GradientBoundary

/-! # Local Hölder regularity

The Hölder estimate on the highest derivative holds for every pair of
points in a neighborhood. This is the Hölder class used for the
regularity of the support function and of the reconstructed boundary.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace PrescribedLp.Gradient

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {α : ℝ} {a : E} {u : E → F} {v : F → G}

structure HolderRegularAt (m : ℕ) (α : ℝ) (u : E → F) (a : E) : Prop where
  cont : ContDiffAt ℝ m u a
  holder : ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U,
    dist (iteratedFDeriv ℝ m u x) (iteratedFDeriv ℝ m u y) ≤ C * dist x y ^ α

namespace HolderRegularAt

theorem congr {w : E → F} (hu : HolderRegularAt m α u a) (he : w =ᶠ[𝓝 a] u) :
    HolderRegularAt m α w a := by
  obtain ⟨C,hC,U,hU,hh⟩ := hu.holder
  have he' := he.iteratedFDeriv ℝ m
  refine ⟨hu.cont.congr_of_eventuallyEq he,C,hC,_,inter_mem hU he',?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  exact (congrArg₂ dist hx' hy').le.trans (hh x hx y hy)

theorem of_contDiff (hα : α ≤ 1) (hu : ContDiffAt ℝ (m+1) u a) :
    HolderRegularAt m α u a := by
  have h : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m u) a :=
    hu.iteratedFDeriv_right (by rw [add_comm])
  obtain ⟨C,U,hU,hC⟩ := h.exists_lipschitzOnWith
  refine ⟨hu.of_le (by simp),C,C.2,_,inter_mem hU (Metric.ball_mem_nhds a
    (by norm_num : (0 : ℝ) < 1 / 2)),?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  apply (hC.dist_le_mul x hx y hy).trans
  apply mul_le_mul_of_nonneg_left _ C.2
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with he | he
  · exact he.symm.le.trans (Real.rpow_nonneg dist_nonneg _)
  have he' : dist x y ≤ 1 := by
    rw [Metric.mem_ball] at hx' hy'
    linarith [dist_triangle_right x y a]
  simpa using Real.rpow_le_rpow_of_exponent_ge he he' hα

theorem deriv (hu : HolderRegularAt (m+1) α u a) :
    HolderRegularAt m α (fderiv ℝ u) a := by
  obtain ⟨C,hC,U,hU,hh⟩ := hu.holder
  refine ⟨hu.cont.fderiv_right (by simp),C,hC,U,hU,fun x hx y hy => ?_⟩
  simpa [iteratedFDeriv_succ_eq_comp_right] using hh x hx y hy

theorem of_deriv (hu : ContDiffAt ℝ (m+1) u a) (h : HolderRegularAt m α (fderiv ℝ u) a) :
    HolderRegularAt (m+1) α u a := by
  obtain ⟨C,hC,U,hU,hh⟩ := h.holder
  refine ⟨by simpa using hu,C,hC,U,hU,fun x hx y hy => ?_⟩
  simpa [iteratedFDeriv_succ_eq_comp_right] using hh x hx y hy

theorem prod {w : E → G} (hu : HolderRegularAt m α u a) (hw : HolderRegularAt m α w a) :
    HolderRegularAt m α (fun x => (u x,w x)) a := by
  obtain ⟨C,hC,U,hU,hh⟩ := hu.holder
  obtain ⟨D,hD,V,hV,hh'⟩ := hw.holder
  refine ⟨hu.cont.prodMk hw.cont,max C D,hC.trans (le_max_left _ _),_,
    inter_mem (inter_mem hU hV) (inter_mem (hu.cont.eventually (by simp))
      (hw.cont.eventually (by simp))),?_⟩
  rintro x ⟨⟨hx,hx'⟩,hu₁,hw₁⟩ y ⟨⟨hy,hy'⟩,hu₂,hw₂⟩
  have he : iteratedFDeriv ℝ m (fun x => (u x,w x)) x -
      iteratedFDeriv ℝ m (fun x => (u x,w x)) y =
      (iteratedFDeriv ℝ m u x - iteratedFDeriv ℝ m u y).prod
      (iteratedFDeriv ℝ m w x - iteratedFDeriv ℝ m w y) := by
    rw [iteratedFDeriv_prodMk hu₁ hw₁ le_rfl,iteratedFDeriv_prodMk hu₂ hw₂ le_rfl]
    rfl
  rw [dist_eq_norm_sub,he,ContinuousMultilinearMap.opNorm_prod,← dist_eq_norm_sub,
    ← dist_eq_norm_sub]
  have hnn := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α
  exact max_le ((hh _ hx _ hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn))
    ((hh' _ hx' _ hy').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))

private theorem dist_zero (u : E → F) (x y : E) :
    dist (iteratedFDeriv ℝ 0 u x) (iteratedFDeriv ℝ 0 u y) = dist (u x) (u y) := by
  rw [iteratedFDeriv_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.dist_eq _ _

private theorem comp_zero (hα : 0 < α) (hv : HolderRegularAt 0 α v (u a))
    (hu : HolderRegularAt 0 α u a)
    (hd : ContDiffAt ℝ 1 v (u a) ∨ ContDiffAt ℝ 1 u a) :
    HolderRegularAt 0 α (v ∘ u) a := by
  refine ⟨hv.cont.comp _ hu.cont,?_⟩
  rcases hd with hd | hd
  · obtain ⟨K,V,hV,hK⟩ := hd.exists_lipschitzOnWith
    obtain ⟨C,hC,U,hU,hh⟩ := hu.holder
    refine ⟨K*C,mul_nonneg K.2 hC,_,inter_mem hU (hu.cont.continuousAt.preimage_mem_nhds hV),?_⟩
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    have hh' : dist (u x) (u y) ≤ C * dist x y ^ α := by
      simpa only [dist_zero] using hh x hx y hy
    simp only [dist_zero,Function.comp_apply,mul_assoc]
    exact (hK.dist_le_mul _ hx' _ hy').trans (mul_le_mul_of_nonneg_left hh' K.2)
  · obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
    obtain ⟨C,hC,V,hV,hh⟩ := hv.holder
    refine ⟨C*(K : ℝ)^α,mul_nonneg hC (Real.rpow_nonneg K.2 _),_,
      inter_mem hU (hu.cont.continuousAt.preimage_mem_nhds hV),?_⟩
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    have hh' : dist (v (u x)) (v (u y)) ≤ C * dist (u x) (u y) ^ α := by
      simpa only [dist_zero] using hh _ hx' _ hy'
    simp only [dist_zero,Function.comp_apply,mul_assoc]
    refine hh'.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← Real.mul_rpow (show (0 : ℝ) ≤ K from K.2) (dist_nonneg (x := x) (y := y))]
    exact Real.rpow_le_rpow dist_nonneg (hK.dist_le_mul _ hx _ hy) hα.le

theorem comp (hα : 0 < α) (hα' : α ≤ 1) (hv : HolderRegularAt m α v (u a))
    (hu : HolderRegularAt m α u a)
    (hd : ContDiffAt ℝ 1 v (u a) ∨ ContDiffAt ℝ 1 u a) :
    HolderRegularAt m α (v ∘ u) a := by
  induction m generalizing E F G with
  | zero => exact comp_zero hα hv hu hd
  | succ m ih =>
    have hu' : ContDiffAt ℝ (m+1) u a := by simpa using hu.cont
    have hu₁ : ContDiffAt ℝ 1 u a := hu.cont.of_le (by simp)
    let L : (F →L[ℝ] G) × (E →L[ℝ] F) → (E →L[ℝ] G) := fun z => z.1.comp z.2
    have hL : ContDiff ℝ (m+1) L := contDiff_fst.clm_comp contDiff_snd
    have h₁ := ih hv.deriv (of_contDiff hα' hu') (.inr hu₁)
    have h₂ := h₁.prod hu.deriv
    have h₃ := ih (of_contDiff hα' hL.contDiffAt) h₂
      (.inl (hL.contDiffAt.of_le (by simp)))
    apply of_deriv (by simpa using hv.cont.comp _ hu.cont)
    apply h₃.congr
    filter_upwards [hu.cont.eventually (by simp),
      hu.cont.continuousAt.eventually (hv.cont.eventually (by simp))] with x hx hx'
    exact fderiv_comp _ (hx'.differentiableAt (by simp)) (hx.differentiableAt (by simp))

theorem smooth_comp (hα : 0 < α) (hα' : α ≤ 1) (hv : ContDiffAt ℝ (m+1) v (u a))
    (hu : HolderRegularAt m α u a) : HolderRegularAt m α (v ∘ u) a :=
  comp hα hα' (of_contDiff hα' hv) hu (.inl (hv.of_le (by simp)))

section Inversion

variable [FiniteDimensional ℝ E]

private theorem inverse_of_comp {A B : E →L[ℝ] E} (he : A.comp B = ContinuousLinearMap.id ℝ E) :
    A.inverse = B := by
  have hh (x : E) : A (B x) = x := DFunLike.congr_fun he x
  have hA : Function.Surjective A.toLinearMap := fun x => ⟨B x,hh x⟩
  apply ContinuousLinearMap.inverse_eq he
  ext x
  exact LinearMap.injective_iff_surjective.mpr hA (hh (A x))

/-- The Hölder estimate for a local inverse. Differentiability up to order
m + 1 of the inverse follows from the usual inverse function theorem. -/
theorem inverse {P Q : E → E} (hα : 0 < α) (hα' : α ≤ 1)
    (hP : HolderRegularAt (m+1) α P (Q a))
    (hQ : ContDiffAt ℝ (m+1) Q a) (he : ∀ᶠ y in 𝓝 a, P (Q y) = y)
    (hi : (fderiv ℝ P (Q a)).IsInvertible) :
    HolderRegularAt (m+1) α Q a := by
  have hQ' : ContDiffAt ℝ 1 Q a := hQ.of_le (by simp)
  have hc := comp hα hα' hP.deriv (of_contDiff hα' hQ) (.inr hQ')
  have hd : ContDiffAt ℝ (m+1) ContinuousLinearMap.inverse ((fderiv ℝ P ∘ Q) a) :=
    hi.contDiffAt_map_inverse
  apply of_deriv hQ
  apply (smooth_comp hα hα' hd hc).congr
  have he' : P ∘ Q =ᶠ[𝓝 a] id := he
  filter_upwards [hQ'.eventually (by simp), hQ.continuousAt.eventually
    (hP.cont.eventually (by simp)),he'.fderiv (𝕜 := ℝ)] with x hx hpx heq
  rw [fderiv_comp _ (hpx.differentiableAt (by simp)) (hx.differentiableAt (by simp)),
     fderiv_id] at heq
  exact (inverse_of_comp heq).symm

end Inversion

end HolderRegularAt

variable {n k ℓ : ℕ} {x y : Ambient n} {s f : Ambient n → ℝ} {p : ℝ}

theorem extend_holder (hα : 0 < α) (hα' : α ≤ 1) (hx : ‖x‖ = 1)
    (hs : HolderRegularAt ℓ α s x) : HolderRegularAt ℓ α (extend s) x := by
  let proj := fun y : Ambient n => ‖y‖⁻¹ • y
  have hn : ContDiffAt ℝ (ℓ+1) (fun u : Ambient n => ‖u‖) x :=
    contDiffAt_id.norm ℝ (show x ≠ 0 by intro h; simp [h] at hx)
  have hc : ContDiffAt ℝ (ℓ+1) proj x := (hn.inv (by simp [hx])).smul contDiffAt_id
  have hs' : HolderRegularAt ℓ α s (proj x) := by simpa [proj,hx]
  have hc' := HolderRegularAt.comp hα hα' hs' (HolderRegularAt.of_contDiff hα' hc)
    (.inr (hc.of_le (by simp)))
  have hh := (HolderRegularAt.of_contDiff hα' hn).prod hc'
  have hm : ContDiff ℝ (ℓ+1) (fun z : ℝ × ℝ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  have hres := HolderRegularAt.smooth_comp hα hα' hm.contDiffAt hh
  exact hres

theorem X_holder (hα : 0 < α) (hα' : α ≤ 1) (hx : ‖x‖ = 1)
    (hs : HolderRegularAt (ℓ+1) α s x) : HolderRegularAt ℓ α (X s) x := by
  let L : (Ambient n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Ambient n :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm
  have hres := HolderRegularAt.smooth_comp hα hα' L.contDiff.contDiffAt
    (extend_holder hα hα' hx hs).deriv
  exact hres

theorem chart_holder (hα : 0 < α) (hα' : α ≤ 1) (hx : ‖x‖ = 1)
    (hs : HolderRegularAt (ℓ+1) α s x) : HolderRegularAt ℓ α (chart s) x := by
  have hn : ContDiffAt ℝ (ℓ+1) (fun u : Ambient n => ‖u‖) x :=
    contDiffAt_id.norm ℝ (show x ≠ 0 by intro h; simp [h] at hx)
  have ht : ContDiffAt ℝ (ℓ+1) (fun z : Ambient n => (‖z‖^2 - 1) • z) x :=
    ((hn.pow 2).sub contDiffAt_const).fun_smul contDiffAt_id
  have ha : ContDiff ℝ (ℓ+1) (fun z : Ambient n × Ambient n => z.1 + z.2) :=
    contDiff_fst.add contDiff_snd
  have hres := HolderRegularAt.smooth_comp hα hα' ha.contDiffAt
    ((X_holder hα hα' hx hs).prod (HolderRegularAt.of_contDiff hα' ht))
  exact hres

def BoundaryHolder (K : Set (Ambient n)) (m : ℕ) (α : ℝ) : Prop :=
  ∀ y ∈ frontier K, ∃ d : Ambient n → ℝ, HolderRegularAt m α d y ∧
    fderiv ℝ d y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, z ∈ frontier K ↔ d z = 0

/-- The boundary has the full Hölder regularity of the support function.
The local Gauss map and its inverse are one derivative less regular. -/
theorem boundary_holder (hn : 0 < n) (hp : Prescribed k p f s) (hℓ : 2 ≤ ℓ)
    (hα : 0 < α) (hα' : α ≤ 1) (hs : ∀ z, ‖z‖ = 1 → HolderRegularAt (ℓ+1) α s z) :
    BoundaryHolder (body s) (ℓ+1) α := by
  have hs' (z) (hz : ‖z‖ = 1) : ContDiffAt ℝ 3 s z :=
    (hs _ hz).cont.of_le (by exact_mod_cast (show 3 ≤ ℓ+1 by omega))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (frontier_iff hn hp hs').mp hy
  have hℓ' : ℓ ≠ 0 := by omega
  obtain ⟨N,hN,he⟩ := local_inverse_exists hn hp hs' hx (m := ℓ)
    (by exact_mod_cast hℓ') (by simpa using (hs _ hx).cont)
  have hc : HolderRegularAt ℓ α (chart s) (N (X s x)) := by
    rw [hN.1]
    exact chart_holder hα hα' hx (hs _ hx)
  obtain ⟨A,hA⟩ := chart_equiv hn hp hx (hs' _ hx)
  have hi : (fderiv ℝ (chart s) (N (X s x))).IsInvertible := by
    rw [hN.1,hA.fderiv]
    exact ⟨A,rfl⟩
  have hn' : HolderRegularAt ℓ α N (X s x) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hℓ'
    have hc' : HolderRegularAt (m+1) α (chart s) (N (X s x)) := by simpa [hm] using hc
    rw [hm]
    exact HolderRegularAt.inverse hα hα' hc'
      (by simpa [hm] using hN.2.1) he hi
  obtain ⟨hd,hd',hw⟩ := defining_regular hx (hs' _ hx) hℓ' hN he
  refine ⟨defining s N,HolderRegularAt.of_deriv hd ?_,hd',hw⟩
  have hh := HolderRegularAt.smooth_comp hα hα' (innerSL ℝ).contDiff.contDiffAt hn'
  exact hh.congr ((defining_near hx (hs' _ hx) hℓ' hN he).mono fun _ hz => hz.1.fderiv)

end PrescribedLp.Gradient

