import WalkChoice

/-!
# A branch keeps the actual price of its selected vertex
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

def inc (w : V → ℝ) (v : V) := max (1 - w v) 0

def raised (E : Finset V) (w : V → ℝ) (i : V) :=
  if i ∈ E then w i + inc w i else w i

def atom (a : ℝ) (u w : V → ℝ) (v : V) := exp (a * (u v - w v))

def factor (a : ℝ) (w : V → ℝ) (i : V) := exp (a * inc w i)

def debt (H : Graph V) (a : ℝ) (u w : V → ℝ) :=
  exp (a * (value u H - value w H))

theorem raised_nn (hw : ∀ i, 0 ≤ w i) (E : Finset V) (i : V) : 0 ≤ raised E w i := by
  unfold raised
  split
  · exact add_nonneg (hw i) (le_max_right _ _)
  exact hw i

theorem up (hw : ∀ i, 0 ≤ w i) (hr : ranked H W r) (E : Finset V) :
    value (raised E w) H ≤ value w H + ∑ i ∈ E, inc w i := by
  refine (budget hr.base hw (raised_nn hw E) E (fun i hi => if_neg hi)).trans ?_
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun i hi => by
    rw [raised,if_pos hi,add_sub_cancel_left,max_eq_left (show 0 ≤ inc w i from le_max_right _ _)]

theorem step (ha : 0 ≤ a) (hu : ∀ i, 1 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (hr : ranked H W r) (he : E ∈ H) :
    debt H a u w ≤ ∑ v ∈ E, atom a u w v * (∏ i ∈ E.erase v, factor a w i) *
      debt (cut H v) a u (raised E w) := by
  have ho : ∀ i ∈ E, 1 ≤ raised E w i := by
    intro i hi
    rw [raised,if_pos hi]
    linarith [show 1 - w i ≤ inc w i from le_max_left _ _]
  obtain ⟨v,hv,hs⟩ := split hr (raised_nn hw E) he ho
  rw [show raised E w v = w v + inc w v from if_pos hv] at hs
  have hc := up hw hr E
  rw [←add_sum_erase E _ hv] at hc
  have hm := buy hr (fun i => zero_le_one.trans (hu i)) v
  refine le_trans ?_ (single_le_sum (f := fun v => atom a u w v *
    (∏ i ∈ E.erase v, factor a w i) * debt (cut H v) a u (raised E w))
    (fun i _ => by unfold atom factor debt; positivity) hv)
  unfold atom factor debt
  rw [←Real.exp_sum,←mul_sum,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  rw [←mul_add,←mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,hs,hc]) ha

theorem cancel_factor (hi : v ∈ E) :
    factor a w v * atom a u (raised E w) v = atom a u w v := by
  unfold factor atom
  rw [raised,if_pos hi,←Real.exp_add]
  congr 1
  ring

end
end Flagship.Containers.Routing.Half.Walk
