import PrescribedLp.GuanLimit

/-!
# The boundary regularity in the theorem of Guan and Guan quoted on p. 2

We apply the regularity argument of §3 once more, with a Lipschitz bound on
the derivative of order ℓ of the datum. The support equation has p = 1.
-/

open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section
namespace PrescribedLp
open PrescribedLp.Gradient Spherical

variable {n k ℓ : ℕ} {γ : ℝ≥0} {g f : Ambient n → ℝ} {u : C2 n γ}

set_option maxHeartbeats 850000

/-- With C^{ℓ,1} data the boundary has one more derivative than in Theorem 1.1. -/
theorem fixed_regularity_lipschitz {q : ℝ} (h : Auxiliary k q (lift u) g (lift u))
    (hk0 : 0 < k) (hk : k ≤ n) (hq : 0 < q) (hγ : 0 < γ) (hg : Positive g)
    (hℓ : 1 ≤ ℓ) (hd : ClassOn ℓ 1 g) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn (ℓ+2) δ (lift u) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, ℓ = m + 1 := ⟨ℓ-1,by omega⟩
  have hv : ClassOn (m+1) (1:ℝ≥0) (lift u) := by
    apply ClassOn.of_smooth (by simp)
    intro x hx
    by_cases hm : m = 0
    · subst m
      exact (lift_reg u (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).of_le (by norm_num)
    have hu := fixed_regularity h hk0 hk hq hγ hg (by omega : 2 ≤ m+1)
      (fun y hy => (hd y hy).cont) (1/2) (by norm_num) (by norm_num)
    simpa using (hu x hx).cont
  have hg' : ClassOn (m+1) (1:ℝ≥0) g := by simpa using hd
  exact regularity_step h hk0 hk hq hγ hg hv hg'

theorem root_inverse_regular (hk : k ≤ n) (hf : Positive f) (hd : ClassOn ℓ 1 f) :
    ClassOn ℓ 1 (rootDatum k (fun x => (f x)⁻¹)) := by
  intro x hx
  let G (t : ℝ) := ((n.choose k : ℝ) * t⁻¹) ^ (k : ℝ)⁻¹
  have hh : ContDiffAt ℝ (ℓ+1) G (f x) :=
    (contDiffAt_const.mul (contDiffAt_id.inv (hf _ hx).ne')).rpow_const_of_ne
      (mul_pos (choose_pos hk) (inv_pos.mpr (hf _ hx))).ne'
  exact HolderRegularAt.smooth_comp zero_lt_one le_rfl hh (hd x hx)

theorem class_lip_one (hℓ : 1 ≤ ℓ) (hd : ClassOn ℓ 1 g) : ClassOn 1 1 g := by
  rcases hℓ.eq_or_lt with rfl | h
  · exact hd
  exact ClassOn.of_smooth le_rfl fun x hx =>
    (hd x hx).cont.of_le (by exact_mod_cast (show 1+1 ≤ ℓ by omega))

/-- For prescribed Sₖ = f the datum in (1.1) is 1/f. -/
theorem guan_prescribed (hk0 : 1 ≤ k) (hk : k < n)
    (hℓ : 1 ≤ ℓ) (hf : Positive f) (he : SymmetricData f) (hd : ClassOn ℓ 1 f) :
    ∃ s, Prescribed k 1 (fun x => (f x)⁻¹) s ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ClassOn (ℓ+2) δ s := by
  let d := fun x => (f x)⁻¹
  have hp : Positive d := fun x hx => inv_pos.mpr (hf x hx)
  have he' : SymmetricData d := fun x hx => congrArg Inv.inv (he x hx)
  have hg := rootDatum_positive hk.le hp
  have hr := root_inverse_regular hk.le hf hd
  obtain ⟨s,γ,hγ,hγ',hc,hs,ha⟩ :=
    guan_support hk0 hk hg (rootDatum_symmetric k he') (class_lip_one hℓ hr)
  obtain ⟨u,hu⟩ := hc.realize hγ hγ'.le
  have hu' (x : Ambient n) (hx : ‖x‖ = 1) : lift u x = s x :=
    hu ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hev : SymmetricData (lift u) := fun x hx => by
    rw [hu' _ (by rwa [norm_neg]),hu' _ hx,hs x hx]
  have hfix := (ha.change_data (v':=lift u) (fun x hx => (hu' x hx).symm)
    (g':=rootDatum k d) (fun _ _ => rfl)).replace_support (lift_regular u)
      (fun x hx => (hu' x hx).symm)
  refine ⟨lift u,(prescribed_iff_auxiliary (Nat.ne_of_gt hk0) hk.le hp hev).mpr ?_,
    fixed_regularity_lipschitz hfix hk0 hk.le zero_lt_one hγ hg hℓ hr⟩
  simpa [exponent] using hfix

/-- The theorem of Guan and Guan quoted on p. 2. The elementary symmetric function is unnormalized. -/
theorem guan_guan (hk0 : 1 ≤ k) (hk : k < n)
    (hℓ : 1 ≤ ℓ) (f : RoundSphere n → ℝ)
    (hf : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) (hd : ClassOn ℓ 1 (sphereExtend f)) :
    ∃ K : Set (Ambient n), IsCompact K ∧ (0 : Ambient n) ∈ interior K ∧
      (∀ z ∈ K, -z ∈ K) ∧ StrictConvex ℝ K ∧
      (∀ α : ℝ, 0 < α → α < 1 → BoundaryHolder K (ℓ+2) α) ∧
      ∀ z ∈ frontier K, ∃ (x : RoundSphere n)
        (e : OrthonormalBasis (Fin n) ℝ (tang (x : Ambient n))) (κ : Fin n → ℝ),
        (∀ y, OuterNormal K z y ↔ y = (x : Ambient n)) ∧
        (∃ N, LocalGauss K z x N ((ℓ+1 : ℕ) : WithTop ℕ∞)) ∧
        (∀ i, 0 < κ i) ∧
        (∀ N : Ambient n → Ambient n, DifferentiableAt ℝ N z →
          (∀ᶠ w in 𝓝[frontier K] z, OuterNormal K w (N w)) →
            ∀ i, fderiv ℝ N z (e i) = κ i • (e i : Ambient n)) ∧
        elem k κ = f x := by
  have hpos : Positive (sphereExtend f) := by
    intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change 0 < sphereExtend f a
    rw [sphereExtend_coe]
    exact hf a
  have he' : SymmetricData (sphereExtend f) := by
    intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change sphereExtend f (-a : RoundSphere n) = sphereExtend f a
    rw [sphereExtend_coe,sphereExtend_coe,he]
  obtain ⟨s,hs,hr⟩ := guan_prescribed hk0 hk hℓ hpos he' hd
  obtain ⟨hg,hb⟩ := hs.to_hypersurface (by omega) (by omega : 2 ≤ ℓ+1) hr
  refine ⟨body s,hg.compact,hg.interior,hg.symmetric,hg.strictlyConvex,hb,?_⟩
  have hc (z) (hz : ‖z‖ = 1) : ContDiffAt ℝ 3 s z :=
    (hr (1/2) (by norm_num) (by norm_num) z hz).cont.of_le
      (by exact_mod_cast (show 3 ≤ ℓ+2 by omega))
  rw [← hg.boundary]
  rintro _ ⟨x,rfl⟩
  have hx := unit_norm x
  obtain ⟨N,_,_,hN,_⟩ := hg.curvature x hx
  obtain ⟨e,κ,hκ,_,heig,heq⟩ := principal_curvatures (by omega) hs hc hx
  refine ⟨x,e,κ,hg.normal x hx,⟨N,hN⟩,hκ,?_,?_⟩
  · rw [hg.boundary]
    exact heig
  · rw [sphereExtend_coe,sub_self,Real.rpow_zero,mul_one] at heq
    apply mul_left_cancel₀ (inv_ne_zero (hf x).ne')
    rw [heq,inv_mul_cancel₀ (hf x).ne']

end PrescribedLp
