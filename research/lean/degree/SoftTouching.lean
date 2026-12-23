import SoftRise

/-!
# A common bound for the number of neighbors in the coloring and in the local sum
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

def PairCap (H : Graph V) :=
  ∀ P : Finset V, P.card = 2 → (above H P).card ≤ 2

def neighborsOf (H : Graph V) (E : Finset V) := H.filter fun F => 2 ≤ (E ∩ F).card

theorem PairCap.sub (hh : PairCap H) (hs : A ⊆ H) : PairCap A := by
  intro P hp
  refine le_trans (card_le_card ?_) (hh P hp)
  intro F hf
  exact mem_filter.mpr ⟨hs (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩

theorem PairCap.count (hh : PairCap H) (E : Finset V) :
    (neighborsOf H E).card ≤ 2*E.card^2 := by
  have hs : neighborsOf H E ⊆ (E.powersetCard 2).biUnion (above H) := by
    intro F hf
    obtain ⟨hf,h⟩ := mem_filter.mp hf
    obtain ⟨P,hp,ht⟩ := exists_subset_card_eq h
    exact mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨hp.trans inter_subset_left,ht⟩,
      mem_filter.mpr ⟨hf,hp.trans inter_subset_right⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => 2) (fun P hp => hh P (mem_powersetCard.mp hp).2)).trans ?_
  rw [sum_const,smul_eq_mul,card_powersetCard,Nat.choose_two_right,sq]
  have := Nat.mul_le_mul_left E.card (Nat.sub_le E.card 1)
  omega

/-- Only pairs of edges in the same class sharing two points are constrained. -/
def Band (H : Graph V) (j : ℕ) : Prop :=
  ∀ E ∈ H, ∀ F ∈ H, 2 ≤ (E ∩ F).card →
    E.card ≤ 2^(F.card-1) ∧ j ≤ 2*F.card^2

theorem Band.inside (hb : Band H j) (he : E ∈ H) (hs : S ⊆ E)
    (hf : F ∈ neighborsOf H S) :
    S.card ≤ 2^(F.card-1) ∧ j ≤ 2*F.card^2 := by
  obtain ⟨hf,h⟩ := mem_filter.mp hf
  obtain ⟨h₁,h₂⟩ := hb _ he _ hf (h.trans (card_le_card (inter_subset_inter hs Subset.rfl)))
  exact ⟨(card_le_card hs).trans h₁,h₂⟩

end
end Flagship.Containers.Routing.Soft.Families
