import EscapeMoment
import PhysicalShape

/-!
# A tail bound uniform in the choice of a fixed short list
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


theorem residual_tail {β : ℝ} (h : Shape k d w k) (hw : 64 ≤ β*w)
    (hr : 64*(k+1)*r ≤ β*Fintype.card I*w)
    (L : Finset (Finset (I × Var k d (choices d k) w (copies d k))))
    (hl : (L.card:ℝ) ≤ (1-β)*Fintype.card I * Fintype.card (Core k d (choices d k))) :
    let Ω := world I k d (choices d k) w (copies d k)
    Robust.mass measure (Ω.filter (fun x => (outside (slots x) (wire x) L).card < 4*r)) ≤
      Real.exp (-((4*(k:ℝ)+1)*r)) * Robust.mass measure Ω := by
  let Ω := world I k d (choices d k) w (copies d k)
  let E := Ω.filter fun x => (outside (slots x) (wire x) L).card < 4*r
  have hf := Nat.cast_le (α:=ℝ) |>.mpr (unlisted_size h.kp L)
  rw [Nat.cast_mul,Nat.cast_add] at hf
  have hd : β * Fintype.card I * Fintype.card (Core k d (choices d k)) ≤
      (unlisted L).card := by linarith only [hl,hf]
  have hm := total_penalty h (unlisted L) (h.room.wp.trans_le h.enough) hd
  dsimp only at hm ⊢
  have hp : Real.exp (-(4*(r:ℝ))) * Robust.mass measure E ≤
      ∑ x ∈ Ω, measure x * Real.exp (-((outside (slots x) (wire x) L).card:ℝ)) := by
    refine markov measure_nn (fun _ _ => (Real.exp_pos _).le) (filter_subset _ _) ?_
    intro x hx
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast (mem_filter.mp hx).2.le))
  simp_rw [outside_exponent] at hp
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(4*(r:ℝ))))
  refine hp.trans (hm.trans ?_)
  rw [← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mass_nn measure_nn _)
  have h₂ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  linarith only [hr,h₂,Nat.cast_nonneg (α:=ℝ) (Fintype.card I),
    Nat.cast_nonneg (α:=ℝ) r,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) r)]

end
end Robust.Explicit
