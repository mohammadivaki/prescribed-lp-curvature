import PrescribedLp.ClassicalRegularity
import PrescribedLp.TraceAlong

/-! # The maximum of the trace for classical solutions

For the auxiliary approximations the shifts V differ from the solutions S.
At a maximum of ΔS + nS either ΔV > 2ΔS + nV or ΔF ≤ nF. The first
alternative is excluded in the limit by strict positivity of the trace.
-/

open Filter Metric Topology Set
open scoped NNReal ContDiff RealInnerProductSpace
noncomputable section

namespace PrescribedLp
open PrescribedLp.Gradient EK Spherical Trace Approximation PrescribedLp.Uniform
variable {n k : ℕ} {a b m M A C q p : ℝ} {α : ℝ≥0}
  {v g f s u : Ambient n → ℝ} {x y : Ambient n}
  {V G F S : ℕ → Ambient n → ℝ}
set_option maxHeartbeats 950000
open Module

theorem Regularization.frames (h : Regularization k q v g s V G S)
    (hk0 : 0 < k) (hk : k ≤ n) :
    ∃ (X : ℕ → Ambient n) (e : ∀ i, OrthonormalBasis (Fin n) ℝ (tang (X i))),
      (∀ j, ‖X j‖ = 1) ∧ (∀ j y, ‖y‖ = 1 → total (S j) y ≤ total (S j) (X j)) ∧
      ∀ j, 2 * lap (S j) (X j) + n * V j (X j) < ∑ i, second (V j) (X j) (e j i) ∨
        ∑ i, second (shiftRhs q (S j) (V j) (G j)) (X j) (e j i) ≤
          n * shiftRhs q (S j) (V j) (G j) (X j) := by
  choose X hx hm using fun i => exists_max_total (s:=S i) ((h.smooth i).lower (by norm_num))
  have hr (j) := shiftRhs_smooth q
    ((h.smooth j _ (hx j)).of_le (m:=2) (by norm_num)) (h.shift j _ (hx j))
    (h.datum j _ (hx j)) ((h.solves j).2.1 _ (hx j)) (h.positive j _ (hx j))
  choose e he using fun j => auxiliary_total hk0 hk (h.homogeneous j) (h.smooth j)
    (h.solves j) (hx j) (hm j) (h.shift j _ (hx j)) (hr j)
  exact ⟨X,e,hx,hm,he⟩

theorem Prescribed.trace_pos (h : Prescribed k p f s) (hn : 0 < n)
    (hd : Smooth 3 (extend s)) (hx : ‖x‖ = 1) : 0 < total (extend s) x := by
  obtain ⟨r,hr,hp,-⟩ := (extend_prescribed h).2.2.2 _ hx
  rw [total_eq hx (extend_homogeneous _) (hd _ hx) hr]
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty

theorem Regularization.trace (h : Regularization k (exponent k p) s (rootDatum k f) s V G S)
    (hk0 : 0 < k) (hk : k ≤ n) (hp : Prescribed k p f s)
    (hf : Positive f) (hf' : Smooth 2 f) (hs : Smooth 2 s) (hd : Smooth 3 (extend s)) :
    TraceAtMaximum k p (extend s) f := by
  obtain ⟨X,e,hx,hm,he⟩ := h.frames hk0 hk
  obtain ⟨x,b,w,hx',hw,hX,hb⟩ := frame_limit hx e
  have hxw (i) : ‖(X ∘ w) i‖ = 1 := hx (w i)
  have h₃ (j) : Smooth 3 ((S ∘ w) j) := (h.smooth (w j)).lower (by norm_num)
  have h₂ (j) : Smooth 2 ((S ∘ w) j) := (h₃ j).lower (by norm_num)
  have hd' := hd.lower (show 2 ≤ (3:WithTop ℕ∞) by norm_num)
  have hu := h.solution_limit.subseq hw
  have hj := hu.moving h₂ hd' hxw hx' hX
  have ht := hj.total (fun i => h₃ i _ (hxw i)) (hd _ hx')
  refine ⟨x,hx',?_,b,?_⟩
  · intro y hy
    have hc := hu.moving h₂ hd' (X:=fun _ => y) (fun _ => hy) hy tendsto_const_nhds
    exact le_of_tendsto_of_tendsto
      (hc.total (fun i => h₃ i _ hy) (hd _ hy)) ht
      (Eventually.of_forall fun j => hm (w j) _ hy)
  have hv := (h.shift_limit.subseq hw).moving (fun j => h.shift (w j))
    (fun _ _ => (annulus_regular (m:=2) hs).contDiffAt) hxw hx' hX
  have hg := (h.datum_limit.subseq hw).moving (fun j => h.datum (w j))
    (fun _ _ => (annulus_regular (m:=2) (rootDatum_smooth hk hf hf')).contDiffAt) hxw hx' hX
  let d (j : ℕ) (i : Fin n) : Ambient n := e (w j) i
  have htV := hv.sum_arc (e:=d) hx' hX hb (u:=extend s)
    (fun y hy => (annulus_eq s hy).trans (extend_eq s hy).symm)
  obtain ⟨_,hr,_,_⟩ := (extend_prescribed hp).2.2.2 _ hx'
  rw [lap_eq (e:=fun i => (b i:Ambient n)) hx' (extend_homogeneous _) (hd _ hx') hr
    (b.orthonormal.comp_linearIsometry (tang x).subtypeₗᵢ) (fun i => mem_tang.mp (b i).prop)] at htV
  have htest := (hj.lap (fun i => h₃ i _ (hxw i)) (hd _ hx')).const_mul 2 |>.add
    (hv.val.const_mul (n:ℝ))
  have hlt : lap (extend s) x < 2 * lap (extend s) x + n * annulus s x := by
    have ht' := hp.trace_pos (hk0.trans_le hk) hd hx'
    rw [lap,extend_eq _ hx',annulus_eq _ hx']
    linarith only [ht']
  have hsol := hj.rhs (exponent k p) hv hg
    (by rw [extend_eq _ hx']; exact hp.2.1 _ hx')
    (by rw [annulus_eq _ hx']; exact hp.2.1 _ hx')
    (fun i => (h.solves (w i)).2.1 _ (hxw i)) (fun i => h.positive (w i) _ (hxw i))
  have heq := fun y hy => shiftRhs_eq hp.2.1 k p f (x:=y) hy
  have hl := hsol.sum_arc (e:=d) hx' hX hb heq
  have hrhs := hsol.val.const_mul (n:ℝ)
  rw [heq x hx'] at hrhs
  apply le_of_tendsto_of_tendsto hl hrhs
  filter_upwards [htV.eventually_lt htest hlt] with j hj'
  exact (he (w j)).resolve_left (not_lt.mpr hj'.le)

end PrescribedLp
