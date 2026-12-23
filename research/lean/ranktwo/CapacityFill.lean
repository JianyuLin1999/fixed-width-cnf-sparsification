import CapacityBest

/-!
# Adding and subtracting a single matrix entry
-/
namespace Flagship.Containers.Routing.Capacity
open Finset
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b : J → ℝ} {c f g : I → J → ℝ}
variable {i k : I} {j : J} {x y : ℝ}

def adjust (f : I → J → ℝ) (i : I) (j : J) (x : ℝ) (k : I) (l : J) :=
  f k l + if k = i ∧ l = j then x else 0

theorem row (hj : j ∈ R) (k : I) :
    ∑ l ∈ R, adjust f i j x k l = (∑ l ∈ R, f k l) + if k=i then x else 0 := by
  by_cases h : k = i <;> simp [adjust,h,sum_add_distrib,hj]

theorem column (hi : i ∈ L) (l : J) :
    ∑ k ∈ L, adjust f i j x k l = (∑ k ∈ L, f k l) + if l=j then x else 0 := by
  by_cases h : l = j <;> simp [adjust,h,sum_add_distrib,hi]

theorem gain (hi : i ∈ L) (hj : j ∈ R) :
    value L R (adjust f i j x) = value L R f + x := by
  simp only [value,row hj,sum_add_distrib]
  simp [hi]

theorem box (hf : 0 ≤ f ∧ f ≤ c) (hl : 0 ≤ f i j + x) (hu : f i j + x ≤ c i j) :
    0 ≤ adjust f i j x ∧ adjust f i j x ≤ c := by
  constructor
  · intro k l
    change 0 ≤ adjust f i j x k l
    unfold adjust
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; exact hl
    · rw [add_zero]
      exact hf.1 k l
  · intro k l
    unfold adjust
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; exact hu
    · rw [add_zero]
      exact hf.2 k l

theorem fill (hf : Best L R a b c f) (hi : i ∈ L) (hj : j ∈ R) (hr : ∑ l ∈ R, f i l < a i)
    (hc : f i j < c i j) : ∑ k ∈ L, f k j = b j := by
  apply (hf.1.2.2 j hj).eq_or_lt.resolve_right
  intro hs
  let x := min (c i j - f i j) (min (a i - ∑ l ∈ R, f i l) (b j - ∑ k ∈ L, f k j))
  have hx : 0 < x := lt_min (sub_pos.mpr hc) (lt_min (sub_pos.mpr hr) (sub_pos.mpr hs))
  have hu : f i j + x ≤ c i j := by
    linarith [show x ≤ c i j - f i j from min_le_left _ _]
  have hf' : Feasible L R a b c (adjust f i j x) := by
    refine ⟨box hf.1.1 (add_nonneg (hf.1.1.1 i j) hx.le) hu,?_,?_⟩
    · intro k hk
      rw [row hj]
      split
      · next h =>
        subst k
        linarith [show x ≤ a i - ∑ l ∈ R, f i l from
          (min_le_right _ _).trans (min_le_left _ _)]
      · rw [add_zero]
        exact hf.1.2.1 k hk
    · intro l hl
      rw [column hi]
      split
      · next h =>
        subst l
        linarith [show x ≤ b j - ∑ k ∈ L, f k j from
          (min_le_right _ _).trans (min_le_right _ _)]
      · rw [add_zero]
        exact hf.1.2.2 l hl
  have hh := hf.2 _ hf'
  rw [gain hi hj] at hh
  linarith

end
end Flagship.Containers.Routing.Capacity
