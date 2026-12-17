import RowBase

/-!
# The law of at most one success in a row
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def paired (X : Finset V) : ℝ := if 2 ≤ X.card then 1 else 0

def doubleRate (a : ℝ) (r : ℕ) := 1 - (1+r*odds a)/(Real.exp a)^r

theorem law_product (hd : Disjoint W U) {f g h : Finset V → ℝ}
    (hu : ∀ X ⊆ W, ∀ Y ⊆ U, h (X ∪ Y) = f X * g Y) (a : ℝ) :
    law (W ∪ U) a h = law W a f * law U a g := by
  unfold law op
  rw [div_mul_div_comm,card_union_of_disjoint hd,pow_add,split_cube hd,sum_mul]
  congr 1
  refine sum_congr rfl fun X hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  have hz := mem_powerset.mp hx
  have ht := mem_powerset.mp hy
  rw [hu X hz Y ht,card_union_of_disjoint (hd.mono hz ht),pow_add]
  ring

theorem at_most_one (W : Finset V) (a : ℝ) :
    law W a paired = doubleRate a W.card := by
  have ht : W.powerset.filter (fun X => ¬ 2 ≤ X.card) = insert ∅ (W.image singleton) := by
    ext X
    simp only [mem_filter,mem_powerset,mem_insert,mem_image]
    constructor
    · rintro ⟨hh,h⟩
      rcases Nat.eq_zero_or_pos X.card with hx|hx
      · exact Or.inl (card_eq_zero.mp hx)
      · obtain ⟨x,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
        exact Or.inr ⟨x,singleton_subset_iff.mp hh,rfl⟩
    · rintro (rfl|⟨x,hx,rfl⟩)
      · simp
      · simp [hx]
  have hu : (∑ X ∈ W.powerset with ¬ 2 ≤ X.card, odds a ^ X.card) =
      1+W.card*odds a := by
    have hz : (∅ : Finset V) ∉ W.image singleton := by simp
    rw [ht,sum_insert hz,sum_image (by intro x _ y _ h; simpa using h)]
    simp
  have hh := sum_filter_add_sum_filter_not W.powerset (fun X => 2 ≤ X.card)
    (fun X => odds a ^ X.card)
  rw [hu,cube_eval,odds_one] at hh
  unfold law op paired
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  rw [eq_sub_of_add_eq hh,sub_div,div_self (by positivity)]
  rfl



end
end Flagship.Containers.Routing
