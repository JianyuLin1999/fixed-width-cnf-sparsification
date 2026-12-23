import DegreeScalar

/-!
# A packing on the original edges retains its labels under projection
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

/-- A fractional matching, with all the sets kept distinct even after projection. -/
def Packed (H : Graph V) (f : Finset V → ℝ) : Prop :=
  (∀ E ∈ H, 0 ≤ f E) ∧ (∀ v, (∑ E ∈ H with v ∈ E, f E) ≤ 1)

theorem Packed.sub (hp : Packed H f) (h : A ⊆ H) : Packed A f := by
  refine ⟨fun E he => hp.1 E (h he),fun v => le_trans ?_ (hp.2 v)⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h)
    (fun E he _ => hp.1 E (mem_filter.mp he).1)

def score (a u : ℝ) (f : Finset V → ℝ) (H : Graph V) (W : Finset V) :=
  ∑ E ∈ H, a * f E * u^((E ∩ W).card - 1)

theorem at_point (hp : Packed H f) (ha : 0 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (v : V) (W : Finset V) :
    0 ≤ score a u f (H.filter fun E => v ∈ E) W ∧
    score a u f (H.filter fun E => v ∈ E) W ≤ a := by
  unfold score
  refine ⟨sum_nonneg fun E he => ?_,?_⟩
  · exact mul_nonneg (mul_nonneg ha (hp.1 E (mem_filter.mp he).1)) (pow_nonneg hu _)
  refine le_trans ?_ (show a * (∑ E ∈ H with v ∈ E, f E) ≤ a from
    mul_le_of_le_one_right ha (hp.2 v))
  rw [mul_sum]
  exact sum_le_sum fun E he =>
    mul_le_of_le_one_right (mul_nonneg ha (hp.1 E (mem_filter.mp he).1))
      (pow_le_one₀ hu hu')

theorem split (v : V) (W : Finset V) (a u : ℝ) (f : Finset V → ℝ) (H : Graph V) :
    score a u f H (insert v W) =
      score a u f (H.filter fun E => v ∉ E) W +
      score a u f (H.filter fun E => v ∈ E) (insert v W) := by
  unfold score
  rw [add_comm,← sum_filter_add_sum_filter_not H (fun E => v ∈ E)]
  congr 1
  refine sum_congr rfl fun E he => ?_
  rw [inter_insert_of_notMem (mem_filter.mp he).2]

theorem lift_price (hv : v ∉ W) (hn : ∀ E ∈ H, (E ∩ W).Nonempty)
    (a u : ℝ) (f : Finset V → ℝ) :
    score a u f (H.filter fun E => v ∈ E) (insert v W) =
      u * score a u f (H.filter fun E => v ∈ E) W := by
  unfold score
  rw [mul_sum]
  refine sum_congr rfl fun E he => ?_
  have h := card_pos.mpr (hn E (mem_filter.mp he).1)
  rw [inter_insert_of_mem (mem_filter.mp he).2,card_insert_of_notMem
    (show v ∉ E ∩ W from fun hm => hv (mem_inter.mp hm).2),
    show (E ∩ W).card+1-1 = ((E ∩ W).card-1)+1 by omega,pow_succ]
  ring

end
end Flagship.Containers.Routing.Degree
