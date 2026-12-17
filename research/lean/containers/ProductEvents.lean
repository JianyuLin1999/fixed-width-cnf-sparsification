import ProductTest

/-!
# Conditioning on the presence of a fixed set
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}


theorem eq_on (p : ℝ) {s : Finset V} {f g : Finset V → ℝ}
    (h : ∀ Y ⊆ s, f Y = g Y) : prodAvg p s f = prodAvg p s g := by
  unfold prodAvg
  refine sum_congr rfl fun Y hy => ?_
  rw [h _ (mem_powerset.mp hy)]

theorem at_top (p : ℝ) (s : Finset V) (f : Finset V → ℝ)
    (h : ∀ Y ⊆ s, Y ≠ s → f Y = 0) : prodAvg p s f = p^s.card * f s := by
  unfold prodAvg
  rw [sum_eq_single_of_mem s (mem_powerset.mpr Subset.rfl)]
  · simp
  intro Y hy he
  simp [h _ (mem_powerset.mp hy) he]

variable [DecidableEq V]

theorem present (p : ℝ) (s t : Finset V) (hs : s ⊆ t) :
    prodAvg p t (fun Y => mark (s ⊆ Y)) = p^s.card := by
  conv => lhs; rw [← sdiff_union_of_subset hs,separate p sdiff_disjoint]
  have ht (X : Finset V) (hx : X ⊆ t \ s) :
      prodAvg p s (fun Y => mark (s ⊆ X ∪ Y)) = p^s.card := by
    rw [at_top]
    · simp
    intro Y hy he
    apply mark_false
    intro h
    apply he
    exact Subset.antisymm hy fun v hv => (mem_union.mp (h hv)).resolve_left
      (fun hi => (mem_sdiff.mp (hx hi)).2 hv)
  exact (eq_on p (g:=fun _ => p^s.card) ht).trans (const _ _ _)

theorem force (p : ℝ) (s t : Finset V) (hs : s ⊆ t) (f : Finset V → ℝ)
    (h : ∀ Y, ¬ s ⊆ Y → f Y = 0) :
    prodAvg p t f = p^s.card * prodAvg p t (fun Y => f (Y ∪ s)) := by
  have ht : t \ s ∪ s = t := sdiff_union_of_subset hs
  conv => lhs; rw [← ht,separate p sdiff_disjoint]
  conv => rhs; rhs; rw [← ht,separate p sdiff_disjoint]
  rw [← scale p (p^s.card) (t \ s)]
  refine eq_on p fun X hx => ?_
  have he : prodAvg p s (fun Y => f (X ∪ Y ∪ s)) = f (X ∪ s) := by
    refine Eq.trans (eq_on p (g:=fun _ => f (X ∪ s)) ?_) (const _ _ _)
    intro Y hy
    rw [union_assoc,union_eq_right.mpr hy]
  rw [he]
  apply at_top
  intro Y hy hne
  apply h
  intro hi
  apply hne
  exact Subset.antisymm hy fun v hv => (mem_union.mp (hi hv)).resolve_left
    (fun hu => (mem_sdiff.mp (hx hu)).2 hv)

end
end Flagship.Containers.Test
