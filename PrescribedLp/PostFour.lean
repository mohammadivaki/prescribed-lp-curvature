import PrescribedLp.ReadC4
import PrescribedLp.JetComposition

/-! # Smooth scalar functions acting on the Banach space of even C⁴ functions -/
open Filter Metric Topology Set TauCeti
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp.Spherical
open PrescribedLp.Gradient

variable {n m : ℕ} {α β : ℝ≥0}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n → Y}

variable {x : Ambient n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200

open scoped Manifold
local instance (n : ℕ) : Fact (Module.finrank ℝ (Ambient n) = n+1) :=
  ⟨by simp [Ambient]⟩

variable {φ : ℝ → ℝ} {w : C4 n α} {U : Set ℝ}


theorem four_of_even (hα : α ≤ 1) {s : Ambient n → ℝ} (he : SymmetricData s)
    (hs : EK.Smooth 4 s) : ∃ v : C4 n α, ∀ p : RoundSphere n, realize4 n α v p = s p := by
  obtain ⟨u,hu⟩ := smooth_value hα (hs.lower (by norm_num))
  have hr (x : Ambient n) (hx : ‖x‖ = 1) : lift u x = s x := by
    let p : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact (lift_coe u p).trans (hu p)
  let a : Even n α := ⟨u,fun x hx =>
    (hr _ (by rwa [norm_neg])).trans ((he _ hx).trans (hr x hx).symm)⟩
  have hc : EK.Smooth 4 (read n α a) := by
    intro x hx
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    have hd : ContMDiff (𝓡 n) 𝓘(ℝ) 4 (value u) := by
      intro p
      rw [show (value u : RoundSphere n → ℝ) = s ∘ Subtype.val from funext hu]
      apply ContMDiffAt.comp _ _ (contMDiff_coe_sphere p)
      exact (hs p (norm_sphere_point p)).contMDiffAt
    change ContDiffAt ℝ 4 (lift u) x
    rw [lift_eq]
    exact contDiffAt_sphereExtend hn (hd _)
  refine ⟨ofEven a,fun p => ?_⟩
  change read n α (embed4 n α (ofEven a)) p = _
  rw [ofEven_eq hc]
  exact hr _ (norm_sphere_point _)

open Classical in
def comp4 (φ : ℝ → ℝ) (w : C4 n α) : C4 n α :=
  if h : ∃ v : C4 n α, ∀ p : RoundSphere n, realize4 n α v p = φ (realize4 n α w p) then
    h.choose else 0

def Within4 (U : Set ℝ) (w : C4 n α) : Prop :=
  ∀ p : RoundSphere n, realize4 n α w p ∈ U

variable {u : C4 n α}

theorem Within4.near (h : Within4 U w) (ho : IsOpen U) : ∀ᶠ u in 𝓝 w, Within4 U u :=
  (realize4_trace w).head.near ho h

theorem Within4.eval (h : Within4 U w) (hα : α ≤ 1)
    (hf : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t) (p : RoundSphere n) :
    realize4 n α (comp4 φ w) p = φ (realize4 n α w p) := by
  have he : SymmetricData (φ ∘ realize4 n α w) :=
    fun x hx => congrArg φ (read_even (embed4 n α w) _ hx)
  have hc : EK.Smooth 4 (φ ∘ realize4 n α w) := by
    intro x hx
    let a : RoundSphere n := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    exact ((hf _ (h a)).of_le (by simp)).comp x (realize4_smooth w (point_ne a))
  have ha : ∃ v : C4 n α, ∀ b : RoundSphere n, realize4 n α v b = φ (realize4 n α w b) :=
    four_of_even hα he hc
  rw [comp4,dite_eq_left ha]
  exact ha.choose_spec p

theorem Within4.eq (h : Within4 U w) (hα : α ≤ 1)
    (hf : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t) (p : RoundSphere n) :
    realize4 n α (comp4 φ w) =ᶠ[𝓝 p.val] φ ∘ realize4 n α w := by
  filter_upwards [eventually_ne_nhds (point_ne p)] with x hx
  change lift (embed4 n α (comp4 φ w)).val x = φ (lift (embed4 n α w).val x)
  rw [lift_point _ hx,lift_point _ hx,← lift_coe,← lift_coe]
  exact h.eval hα hf _

theorem Within4.traced (h : Within4 U w) (hα : α ≤ 1) (ho : IsOpen U)
    (hf : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t) :
    TracedTo (Subtype.val : RoundSphere n → Ambient n) w 4
      (fun u => realize4 n α (comp4 φ u)) :=
  ((realize4_trace w).post (φ:=φ) fun p => (hf _ (h p)).of_le (by simp)).congr
    ((h.near ho).mono fun _ hu p => (hu.eq hα hf p).symm)

end PrescribedLp.Spherical
