import SoftHot

/-!
# A decreasing penalty for each complete edge
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

/-- The upper link includes the marked points. -/
def above (H : Graph V) (P : Finset V) := H.filter fun E => P ⊆ E

/-- It suffices to check pairs, by monotonicity in the marked set. -/
def Light (H : Graph V) (x : ℝ) : Prop :=
  ∀ P : Finset V, 2 ≤ P.card → ∑ E ∈ above H P, x^(E.card-1) ≤ 1

def toll (x : ℝ) (E : Finset V) := x^(E.card-1) / 2^E.card

def energy (H : Graph V) (x : ℝ) (X : Finset V) :=
  ∑ E ∈ H, toll x E * bit (E ⊆ X)

omit [DecidableEq V] in
theorem toll_nn (hx : 0 ≤ x) (E : Finset V) : 0 ≤ toll x E := by
  unfold toll
  positivity

omit [DecidableEq V] in
theorem zero (hl : Legal H X) (x : ℝ) : energy H x X = 0 := by
  exact sum_eq_zero fun E he => by simp [bit,hl E he]

omit [DecidableEq V] in
theorem monotone (H : Graph V) (hx : 0 ≤ x) : Monotone (energy H x) := by
  intro X Y hxy
  refine sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ (toll_nn hx E)
  change X ⊆ Y at hxy
  by_cases h : E ⊆ X
  · rw [bit,if_pos h,bit,if_pos (h.trans hxy)]
  · rw [bit,if_neg h,bit]
    split <;> norm_num

omit [DecidableEq V] in
theorem energy_nn (H : Graph V) (hx : 0 ≤ x) (X : Finset V) : 0 ≤ energy H x X :=
  sum_nonneg fun E _ => mul_nonneg (toll_nn hx E) (by unfold bit;split <;> norm_num)

theorem cost_mono (hf : Monotone f) (W : Finset V) (ha : 0 ≤ a) (ht : a ≤ t) :
    cost W f a ≤ cost W f t := by
  refine neg_le_neg (Real.log_le_log (positive W (ha.trans ht) f) ?_)
  conv_lhs => rw [←sub_add_cancel t a,←law_union]
  refine le_trans (law_mono (sub_nonneg.mpr ht) (g:=fun _ => law W a (wt f))
    fun X _ => ?_) (law_const ..).le
  exact law_mono ha fun Y _ => Real.exp_le_exp.mpr (neg_le_neg (hf subset_union_right))

end
end Flagship.Containers.Routing.Soft
