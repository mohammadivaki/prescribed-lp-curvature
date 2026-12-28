import PrescribedLp.Height

/-! # The data in (3.3) and restriction to the unit sphere -/

noncomputable section

open Set Metric

namespace PrescribedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Ambient n → ℝ}

def blend (f : Ambient n → ℝ) (t : ℝ) (x : Ambient n) := t * f x + (1-t)

@[simp] theorem blend_zero (f : Ambient n → ℝ) : blend f 0 = fun _ ↦ 1 := by
  ext x
  simp [blend]

@[simp] theorem blend_one (f : Ambient n → ℝ) : blend f 1 = f := by
  ext x
  simp [blend]

theorem blend_pos (hf : Positive f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Positive (blend f t) := by
  intro x hx
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, blend_zero]
    exact one_pos
  exact add_pos_of_pos_of_nonneg (mul_pos h (hf x hx)) (sub_nonneg.mpr ht.2)

/-- Restriction to the unit sphere. -/
def restrictSphere (j : E →ₗ[ℝ] (Ambient n → ℝ)) :
    E →ₗ[ℝ] (sphere (0 : Ambient n) 1 → ℝ) where
  toFun s x := j s x
  map_add' u s := by ext x; simp
  map_smul' a s := by ext x; simp

theorem norm_sphere_point (x : sphere (0 : Ambient n) 1) : ‖x.val‖ = 1 := by
  simp

end PrescribedLp
