import PrescribedLp.Elementary
import PrescribedLp.ChouWangBasic

/-! # The prescribed and auxiliary equations on the unit sphere

We represent a function on the sphere by any ambient extension near the sphere.
Only derivatives along great circles enter the equations. The principal radii
are specified by the Courant–Fischer characterization in increasing order.
-/

open scoped InnerProductSpace Topology
open Module
noncomputable section
namespace PrescribedLp
open ChouWang

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

variable {n k : ℕ}

def tang (x : Ambient n) : Submodule ℝ (Ambient n) := (ℝ ∙ x)ᗮ

theorem mem_tang {x v : Ambient n} : v ∈ tang x ↔ ⟪x,v⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

theorem tang_dim {x : Ambient n} (hx : ‖x‖ = 1) : finrank ℝ (tang x) = n := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  have h := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn, finrank_euclideanSpace_fin] at h
  unfold tang
  omega

/-- Spherical Hessian plus the metric times v on a unit tangent vector. -/
def radiiForm (s v : Ambient n → ℝ) (x u : Ambient n) : ℝ :=
  deriv (deriv (s ∘ arc x u)) 0 + v x

/-- A lower bound on the Rayleigh quotient on a subspace of codimension at most i. -/
def rayBounds (x : Ambient n) (Q : Ambient n → ℝ) (i : Fin n) : Set ℝ :=
  {b | ∃ L : Submodule ℝ (Ambient n), L ≤ tang x ∧ n - i.val ≤ finrank ℝ L ∧
    ∀ u ∈ L, ‖u‖ = 1 → b ≤ Q u}

def HasRadii (x : Ambient n) (Q : Ambient n → ℝ) (r : Fin n → ℝ) : Prop :=
  ∀ i, IsGreatest (rayBounds x Q i) (r i)

variable {x : Ambient n} {P Q : Ambient n → ℝ} {a b : Fin n → ℝ}

theorem HasRadii.mono (ha : HasRadii x P a) (hb : HasRadii x Q b)
    (h : ∀ u, ‖u‖ = 1 → ⟪x,u⟫_ℝ = 0 → P u ≤ Q u) (i : Fin n) : a i ≤ b i := by
  apply (hb i).2
  obtain ⟨L, ht, hd, hL⟩ := (ha i).1
  exact ⟨L, ht, hd, fun u hu hn => (hL u hu hn).trans (h u hn (mem_tang.mp (ht hu)))⟩

theorem HasRadii.unique (ha : HasRadii x P a) (hb : HasRadii x P b) : a = b :=
  funext fun i => (ha i).unique (hb i)

theorem HasRadii.const (hx : ‖x‖ = 1) (c : ℝ) : HasRadii x (fun _ => c) (fun _ => c) := by
  intro i
  constructor
  · exact ⟨tang x, le_rfl, by rw [tang_dim hx]; exact Nat.sub_le _ _, fun _ _ _ => le_rfl⟩
  · rintro b ⟨L, _, hd, hL⟩
    have := (finrank_pos_iff (R := ℝ) (M := L)).mp (by omega)
    obtain ⟨u,hu⟩ := exists_ne (0 : L)
    let w : L := (‖u‖⁻¹ : ℝ) • u
    have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
    exact hL w w.prop hw

theorem HasRadii.congr (ha : HasRadii x P a)
    (h : ∀ u, ‖u‖ = 1 → ⟪x,u⟫_ℝ = 0 → P u = Q u) : HasRadii x Q a := by
  intro i
  have he : rayBounds x P i = rayBounds x Q i := by
    ext z
    constructor
    · rintro ⟨L,hL,hd,hl⟩
      exact ⟨L,hL,hd,fun u hu hu' => (hl u hu hu').trans_eq (h u hu' (mem_tang.mp (hL hu)))⟩
    · rintro ⟨L,hL,hd,hl⟩
      exact ⟨L,hL,hd,fun u hu hu' => (hl u hu hu').trans_eq (h u hu' (mem_tang.mp (hL hu))).symm⟩
  rw [← he]
  exact ha i

theorem HasRadii.constant_function (hx : ‖x‖ = 1) (c : ℝ) (v : Ambient n → ℝ) :
    HasRadii x (radiiForm (fun _ => c) v x) (fun _ => v x) := by
  apply (HasRadii.const hx (v x)).congr
  intros
  simp [radiiForm, Function.comp_def]

/-- Regularity needed for the second derivative test. -/
def Regular (s : Ambient n → ℝ) : Prop :=
  (∀ x, ‖x‖ = 1 → ContinuousAt s x) ∧
  ∀ x u, ‖x‖ = 1 → ‖u‖ = 1 → ⟪x,u⟫_ℝ = 0 → ContDiffAt ℝ 2 (s ∘ arc x u) 0

def Positive (s : Ambient n → ℝ) : Prop := ∀ x, ‖x‖ = 1 → 0 < s x

def SymmetricData (s : Ambient n → ℝ) : Prop := ∀ x, ‖x‖ = 1 → s (-x) = s x

theorem regular_const (n : ℕ) (c : ℝ) : Regular (fun _ : Ambient n => c) :=
  ⟨fun _ _ => continuousAt_const, fun _ _ _ _ _ => contDiffAt_const⟩

/-- The support-function equation (1.1) with c = 1 and unnormalized curvatures. -/
def Prescribed (k : ℕ) (p : ℝ) (f s : Ambient n → ℝ) : Prop :=
  Regular s ∧ Positive s ∧ SymmetricData s ∧
    ∀ x, ‖x‖ = 1 → ∃ r : Fin n → ℝ, HasRadii x (radiiForm s s x) r ∧
      (∀ i, 0 < r i) ∧ f x * s x ^ (p-1) * curvature k r = 1

/-- Section 3, with normalized polynomials. Here g denotes the datum in (3.2). -/
def Auxiliary (k : ℕ) (q : ℝ) (v g s : Ambient n → ℝ) : Prop :=
  Regular s ∧ Positive s ∧
    ∀ x, ‖x‖ = 1 → ∃ r : Fin n → ℝ, HasRadii x (radiiForm s v x) r ∧
      (∀ i, 0 < r i) ∧ speed k r = s x ^ q * g x / v x

end PrescribedLp
