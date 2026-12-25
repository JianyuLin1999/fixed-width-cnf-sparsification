import MixLaw

/-!
# Witness costs under erasing or forcing a coordinate
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {D : Finset V → Prop} {A : I → Finset V → Prop} {B : Finset I} {v : V}

def votes (J : Finset I) (a : I → ℝ) (A : I → Finset V → Prop) (E : Finset V) :=
  ∑ i ∈ J, if A i E then 0 else a i

def paid (W : Finset V) (J : Finset I) (a : I → ℝ)
    (A : I → Finset V → Prop) (D : Finset V → Prop) :=
  ∀ X ⊆ W, ¬ D X → ∃ E ⊆ X, E.Nonempty ∧ (E.card:ℝ) ≤ votes J a A E

def shift (A : I → Finset V → Prop) (v : V) (B : Finset I) (i : I) (X : Finset V) :=
  if i ∈ B then A i X else A i (insert v X)

theorem down_shift (ha : ∀ i ∈ J, down (A i)) (v : V) (B : Finset I) :
    ∀ i ∈ J, down (shift A v B i) := by
  intro i hi X Y hs
  unfold shift
  by_cases h : i ∈ B
  · rw [if_pos h,if_pos h]
    exact ha i hi hs
  rw [if_neg h,if_neg h]
  exact ha i hi (insert_subset_insert v hs)

theorem votes_add (ha : ∀ i ∈ J, 0 ≤ a i) (hd : ∀ i ∈ J, down (A i)) (v : V)
    (B : Finset I) (E : Finset V) :
    votes J a A E ≤ votes J a (shift A v B) E := by
  refine sum_le_sum fun i hi => ?_
  have hm : shift A v B i E → A i E := by
    unfold shift
    split
    · exact id
    exact hd i hi (subset_insert _ _)
  split_ifs with h h' <;> first | exact le_rfl | exact ha i hi | exact (h (hm (by assumption))).elim

theorem votes_drop (ha : ∀ i ∈ J, 0 ≤ a i) (hb : B ⊆ J) (v : V)
    (A : I → Finset V → Prop) (E : Finset V) :
    votes J a A (insert v E) ≤ votes J a (shift A v B) E + ∑ i ∈ B, a i := by
  have he : (∑ i ∈ B, a i) = ∑ i ∈ J, if i ∈ B then a i else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hb]
  rw [he,votes,votes,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : i ∈ B
  · simp only [shift,if_pos h]
    split_ifs <;> linarith [ha i hi]
  simp [shift,h]

end
end Flagship.Containers.Routing.Rounding.Mixture
