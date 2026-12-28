import PrescribedLp.Theorem33

/-! # The auxiliary equation on the round sphere

We write (3.2) with the normalized elementary symmetric functions of §3.
Uniqueness holds among all admissible C² solutions on the sphere.
-/
open Metric Filter Topology Set TauCeti
open scoped RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace PrescribedLp
open Spherical

local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {n k : ℕ} {q a M α : ℝ} {v f s : RoundSphere n → ℝ}
set_option maxHeartbeats 850000

/-- The normalized elementary symmetric function on p. 8. -/
def normalizedElem (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  elem k r / (n.choose k : ℝ)

theorem normalizedElem_one (hk : k ≤ n) :
    normalizedElem k (fun _ : Fin n => 1) = 1 := by
  rw [normalizedElem,elem_const,one_pow,mul_one,div_self (choose_pos hk).ne']

theorem speed_eq_quotient (hk : k ≤ n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    speed k r = (normalizedElem n r / normalizedElem (n-k) r) ^ (k : ℝ)⁻¹ := by
  rw [speed,curvature_quotient hk hr,normalizedElem,normalizedElem,Nat.choose_self,
    Nat.cast_one,div_one,Nat.choose_symm hk,div_div_eq_mul_div,div_div_eq_mul_div,mul_comm]

/-- Admissibility and (3.2) for functions on the sphere. -/
def Solves32 (k : ℕ) (q : ℝ) (v f s : RoundSphere n → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ) 2 s ∧ (∀ x, 0 < s x) ∧
  ∀ x : RoundSphere n, ∃ r : Fin n → ℝ,
    HasRadii x (radiiForm (sphereExtend s) (sphereExtend v) x) r ∧
    (∀ i, 0 < r i) ∧
    (normalizedElem n r / normalizedElem (n-k) r) ^ (k : ℝ)⁻¹ = s x ^ q * f x / v x

theorem eq_3_2_iff (hk : k ≤ n) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) 2 s) :
    Solves32 k q v f s ↔ Auxiliary k q (sphereExtend v) (sphereExtend f) (sphereExtend s) := by
  constructor
  · rintro ⟨_,hp,h⟩
    refine ⟨regular_of_contDiffAt (fun x hx =>
      contDiffAt_sphereExtend (x:=x) (by intro h0; simp [h0] at hx) (hs _)),?_,?_⟩
    · intro x hx
      let z : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      exact (hp z).trans_eq (sphereExtend_coe s z).symm
    · intro x hx
      let z : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      obtain ⟨r,hr,hr',he⟩ := h z
      refine ⟨r,hr,hr',?_⟩
      change speed k r = sphereExtend s z ^ q * sphereExtend f z / sphereExtend v z
      rwa [speed_eq_quotient hk hr',sphereExtend_coe,sphereExtend_coe,sphereExtend_coe]
  · intro h
    refine ⟨hs,fun x => (h.2.1 x (norm_sphere_point x)).trans_eq (sphereExtend_coe s x),?_⟩
    intro x
    obtain ⟨r,hr,hr',he⟩ := h.2.2 x (norm_sphere_point x)
    refine ⟨r,hr,hr',?_⟩
    rwa [speed_eq_quotient hk hr',sphereExtend_coe,sphereExtend_coe,sphereExtend_coe] at he

/-- The fixed point equation of §3 with the datum from (1.1).
The binomial coefficient accounts for the normalization in (3.2). -/
theorem eq_3_2_iff_prescribed (hk₀ : 0 < k) (hk : k ≤ n) (p : ℝ)
    (hf : ∀ x, 0 < f x) (hs : ContMDiff (𝓡 n) 𝓘(ℝ) 2 s) (he : ∀ x, s (-x) = s x) :
    Solves32 k (1 + (p-1)/k) s (fun x => ((n.choose k : ℝ) * f x) ^ (k : ℝ)⁻¹) s ↔
      Prescribed k p (sphereExtend f) (sphereExtend s) := by
  have hp : Positive (sphereExtend f) := by
    intro x hx
    let z : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (hf z).trans_eq (sphereExtend_coe f z).symm
  have he' : SymmetricData (sphereExtend s) := by
    intro x hx
    let z : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change sphereExtend s (-z : RoundSphere n) = sphereExtend s z
    rw [sphereExtend_coe,sphereExtend_coe,he]
  have hg (x : Ambient n) (hx : ‖x‖ = 1) :
      sphereExtend (fun z => ((n.choose k : ℝ) * f z) ^ (k : ℝ)⁻¹) x =
        rootDatum k (sphereExtend f) x := by
    let z : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    change sphereExtend (fun w => ((n.choose k : ℝ) * f w) ^ (k : ℝ)⁻¹) z =
      rootDatum k (sphereExtend f) z
    rw [rootDatum,sphereExtend_coe,sphereExtend_coe]
  rw [eq_3_2_iff hk hs,prescribed_iff_auxiliary hk₀.ne' hk hp he',exponent,add_comm 1]
  exact ⟨fun h => h.change_data (fun _ _ => rfl) hg,
    fun h => h.change_data (fun _ _ => rfl) (fun x hx => (hg x hx).symm)⟩

private theorem restrict_eq_near {u : Ambient n → ℝ} (h : Ray u)
    {x : Ambient n} (hx : ‖x‖ = 1) :
    sphereExtend (fun z : RoundSphere n => u z) =ᶠ[𝓝 x] u := by
  filter_upwards [eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] with y hy
  rw [sphereExtend_of_ne_zero _ hy]
  exact h.scale _ (inv_pos.mpr (norm_pos_iff.mpr hy)) _

private theorem restrict_holder {u : Ambient n → ℝ} (h : Ray u)
    (hu : HolderBound 5 α u M) :
    HolderBound 5 α (sphereExtend (fun z : RoundSphere n => u z)) M := by
  constructor
  · intro j hj x hx
    rw [((restrict_eq_near h hx).iteratedFDeriv ℝ j).self_of_nhds]
    exact hu.1 j hj x hx
  · intro x hx y hy
    rw [((restrict_eq_near h hx).iteratedFDeriv ℝ 5).self_of_nhds,
      ((restrict_eq_near h hy).iteratedFDeriv ℝ 5).self_of_nhds]
    exact hu.2 x hx y hy

private theorem restrict_auxiliary {u : Ambient n → ℝ} (hk : k ≤ n)
    (h : Ray u) (hu : Auxiliary k q (sphereExtend v) (sphereExtend f) u) :
    Solves32 k q v f (fun z : RoundSphere n => u z) := by
  have hd := sphere_smooth_of_contDiffAt
    (u:=u) (fun x hx => h.smooth x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)))
  apply (eq_3_2_iff hk hd).mpr
  exact hu.replace_support (regular_of_contDiffAt (fun x hx =>
    contDiffAt_sphereExtend (x:=x) (by intro h0; simp [h0] at hx) (hd _)))
    (fun x hx => (restrict_eq_near h hx).self_of_nhds.symm)

private theorem restrict_unique {u : Ambient n → ℝ} (hk : k ≤ n)
    (hu : ∀ w, Auxiliary k q (sphereExtend v) (sphereExtend f) w →
      ∀ x, ‖x‖ = 1 → u x = w x) :
    ∀ w, Solves32 k q v f w → w = (fun z : RoundSphere n => u z) := by
  intro w hw
  funext x
  exact (sphereExtend_coe w x).symm.trans
    (hu _ ((eq_3_2_iff hk hw.1).mp hw) x (norm_sphere_point x)).symm

private theorem restrict_class {u : Ambient n → ℝ} (h : Ray u) (hu : ClassOn 5 α u) :
    ClassOn 5 α (sphereExtend (fun z : RoundSphere n => u z)) :=
  fun x hx => (hu x hx).congr (restrict_eq_near h hx)

/-- Theorem 3.3 on the round sphere, with a single solution for all exponents. -/
theorem theorem_3_3_sphere (hk₀ : 1 ≤ k) (hk : k < n) (hq : 1 < q)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) 4 v) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 4 f)
    (hvp : ∀ x, 0 < v x) (hfp : ∀ x, 0 < f x) :
    ∃ s, Solves32 k q v f s ∧ (∀ w, Solves32 k q v f w → w = s) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ) 5 s ∧ ∀ α : ℝ, 0 < α → α < 1 →
        ClassOn 5 α (sphereExtend s) ∧ ∃ C, 0 < C ∧ HolderBound 5 α (sphereExtend s) C := by
  have pos (g : RoundSphere n → ℝ) (hg : ∀ x, 0 < g x) : Positive (sphereExtend g) := by
    intro x hx
    let z : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (hg z).trans_eq (sphereExtend_coe g z).symm
  have sm (g : RoundSphere n → ℝ) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 4 g) :
      EK.Smooth 4 (sphereExtend g) :=
    fun x hx => contDiffAt_sphereExtend (x:=x) (by intro h0; simp [h0] at hx) (hg _)
  obtain ⟨u,hu,hr,huniq,hreg⟩ :=
    theorem_3_3 hk₀ hk.le hq (pos _ hvp) (pos _ hfp) (sm _ hv) (sm _ hf)
  refine ⟨_,restrict_auxiliary hk.le hr hu,restrict_unique hk.le huniq,?_,?_⟩
  · intro x
    apply ContMDiffAt.comp _ _ (contMDiff_coe_sphere x)
    exact ((hreg (1/2) (by norm_num) (by norm_num)).1 x (norm_sphere_point x)).cont.contMDiffAt
  · intro δ hδ hδ'
    obtain ⟨hc,C,hC,hb⟩ := hreg δ hδ hδ'
    exact ⟨restrict_class hr hc,C,hC,restrict_holder hr hb⟩

/-- The uniform estimate for the solution of (3.2) with fixed bounds for the data. -/
theorem theorem_3_3_sphere_uniform (hk₀ : 1 ≤ k) (hk : k < n) (hq : 1 < q)
    (hα : 0 < α) (hα' : α < 1) (ha : 0 < a) (hM : 0 < M) :
    ∃ C, 0 < C ∧ ∀ v f : RoundSphere n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 4 v →
      ContMDiff (𝓡 n) 𝓘(ℝ) 4 f → (∀ x, a ≤ v x) → (∀ x, a ≤ f x) →
      SphereNormLE 4 v M → SphereNormLE 4 f M →
      ∀ s, Solves32 k q v f s → HolderBound 5 α (sphereExtend s) C := by
  obtain ⟨C,hC,hall⟩ := theorem_3_3_uniform hk₀ hk hq hα hα' ha hM
  refine ⟨C,hC,?_⟩
  intro v f hv hf hvp hfp hvM hfM s hs
  obtain ⟨u,_,hr,huniq,_,hb⟩ := hall v f hv hf hvp hfp hvM hfM
  rw [restrict_unique hk.le huniq _ hs]
  exact restrict_holder hr hb

end PrescribedLp
