import PairProduct

/-!
# A weight-preserving involution for the bipartite double cover
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Profile

/-- The choice depends only on the union. If the union cannot be split
into two legal sets we may use the identity permutation. -/
def side (H : Graph V) (U : Finset V) : Finset V :=
  if h : ∃ S, Legal H S ∧ Legal H (U \ S) then h.choose else U

def exchange (S X Y : Finset V) := (X ∩ S) ∪ (Y \ S)

def switch (H : Graph V) (z : Finset V × Finset V) :=
  let S := side H (z.1 ∪ z.2)
  (exchange S z.1 z.2,exchange S z.2 z.1)

theorem exchange_union (A X Y : Finset V) :
    exchange A X Y ∪ exchange A Y X = X ∪ Y := by
  ext i
  simp only [exchange,mem_union,mem_inter,mem_sdiff]
  tauto

theorem exchange_inter (A X Y : Finset V) :
    exchange A X Y ∩ exchange A Y X = X ∩ Y := by
  ext i
  simp only [exchange,mem_union,mem_inter,mem_sdiff]
  tauto

theorem exchange_twice (A X Y : Finset V) :
    exchange A (exchange A X Y) (exchange A Y X) = X := by
  ext i
  simp only [exchange,mem_union,mem_inter,mem_sdiff]
  tauto

theorem involution (H : Graph V) : Involutive (switch H) := by
  rintro ⟨X,Y⟩
  simp only [switch,exchange_union,exchange_twice]

theorem stable {z : Finset V × Finset V} (hz : z ∈ W.powerset ×ˢ W.powerset)
    (H : Graph V) : switch H z ∈ W.powerset ×ˢ W.powerset := by
  have hs : (switch H z).1 ∪ (switch H z).2 ⊆ W := by
    simp only [switch,exchange_union]
    exact union_subset (mem_powerset.mp (mem_product.mp hz).1)
      (mem_powerset.mp (mem_product.mp hz).2)
  exact mem_product.mpr ⟨mem_powerset.mpr (subset_union_left.trans hs),
    mem_powerset.mpr (subset_union_right.trans hs)⟩

theorem preserve (H : Graph V) (z : Finset V × Finset V) (w : V → ℝ) (t : ℝ) :
    Profile.line w t (switch H z).1 * Profile.line w t (switch H z).2 = Profile.line w t z.1 * Profile.line w t z.2 := by
  unfold Profile.line
  rw [←prod_union_inter]
  simp only [switch,exchange_union,exchange_inter]
  exact prod_union_inter

end
end Flagship.Containers.Routing.Pair
