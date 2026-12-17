import ShiftBudget

/-!
# Uniform pruning up to a prescribed fraction of the entire core alphabet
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


variable {β : ℝ}

/-- The estimate is useful also with a shrinking missing fraction. -/
structure Admissible (k t w r : ℕ) (β : ℝ) : Prop where
  positive : 0 ≤ β
  gap : 64 ≤ β*w
  many : 4*t ≤ r
  reserve : 64*(k+1)*r ≤ β*t*w

theorem certificate (h : Shape k d w k) (a : Admissible k (Fintype.card I) w r β)
    {S : Finset (Finset (I × Var k d (choices d k) w (copies d k)))}
    (hs : (S.card:ℝ) ≤ (1-β)*Fintype.card I*Fintype.card (Core k d (choices d k))) :
    Certificate (world I k d (choices d k) w (copies d k))
      measure present slots wire (rate d k) (k+1) r S := by
  have hh := a.many
  refine ⟨measure_nn,rate_nonneg _ _,rate_one h,fun _ => stack_separate,
    price_ok h.kp a.positive hs (by omega),?_⟩
  intro Q
  refine discount (tilt_pos d).le (tilt_small h) (rate_large h) (mass_nn measure_nn _) ?_ ?_
  · rw [precise h.kp, pow_right_comm]
    refine (mass_mono measure_nn ?_).trans (stack_pins (square_rate d k) Q)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  intro hj
  have he := (Nat.cast_le (α:=ℝ) |>.mpr (residual_size S Q)).trans hs
  refine (mass_mono measure_nn ?_).trans (residual_tail h a.gap a.reserve (residual S Q) he)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,small_escape hj (mem_filter.mp hx).2⟩

theorem raw_bound (hk : 2 ≤ k) (h : Shape k d w k)
    (a : Admissible k (Fintype.card I) w r β)
    {S W : Finset (Finset (I × Var k d (choices d k) w (copies d k)))}
    (hw : Controlled S W)
    (hs : (S.card:ℝ) ≤ (1-β)*Fintype.card I*Fintype.card (Core k d (choices d k))) :
    let Z := layer I (solutions k d (choices d k) w (copies d k))
    ((W ∩ Z).card:ℝ) ≤
      ((2:ℝ)^Fintype.card I * Real.exp (-(r:ℝ)/2) + Real.exp (-(loss k (k+1)))^r) * Z.card +
      ((W \ Z).card:ℝ) / (copies d k:ℝ)^r := by
  have ha : (1:ℝ) ≤ copies d k := by exact_mod_cast copies_pos d k
  apply certified_count hk (choices_pos d k) (by omega) ha (ample_weight h) hw
  intro B _
  exact certificate h a ((Nat.cast_le.mpr (footprint_small B S)).trans hs)

end
end Robust.Explicit
