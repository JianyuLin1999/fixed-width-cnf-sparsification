import PivotShort
import PivotPile

/-!
# Combining the two families of permutation constraints
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem restricted_injection (hm : 0 < m) (hw : W.card = m) (hj : J ⊆ pairs m)
    (hd : Deg J Δ) (hl : Valid L) (hb : Disjoint W (heavy m Δ L))
    (ht : total m Δ L ≤ m / 32) (hs : T ⊆ W)
    (hy : (T.card:ℝ) * breadth Δ D ≤ m / 32) :
    ∃ f : Fin n → Fin m, Set.InjOn f W ∧ separated J (T.image f) D ∧
      ∀ C ∈ L, vertices C ⊆ W → ¬respects C J f := by
  let z : Fin m := ⟨0,hm⟩
  let I := pile z J W L ∪ short z J D T
  have hh (i : Ticket n m) (hi : i ∈ I) : i.1.Nonempty ∧ i.1 ⊆ W := by
    rcases mem_union.mp hi with hi | hi
    · exact pile_support hl hi
    exact short_support hs hi
  have hx : Light Prod.fst Prod.snd I := by
    constructor
    · intro v
      have h : bill (atDom v) I ≤ 1/8 := by
        refine (bill_join ..).trans ?_
        have h₁ := pile_dom z v hj hd hl hb
        have h₂ := short_dom z v hm hj hd hy
        linarith
      convert h using 1
      unfold bill charge
      refine sum_congr rfl fun i _ => ?_
      by_cases ha : v ∈ i.1 <;> simp [atDom,ha]
    intro a
    have h : bill (atRan a) I ≤ 1/8 := by
      refine (bill_join ..).trans ?_
      have h₁ := pile_ran z a hm hj hd hl ht W
      have h₂ := short_ran z a hm hj hd ((card_le_card hs).trans_eq hw) hy
      linarith
    convert h using 1
    unfold bill charge
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : a ∈ i.1.image i.2 <;> simp [atRan,ha]
  obtain ⟨f,hf,hg⟩ := permutation_lll hm hw hh hx
  refine ⟨f,hf,short_separates (z₀:=z) (fun _ hi => hg _ (mem_union_right _ hi)),?_⟩
  intro C hc hu hr
  obtain ⟨i,hi,h⟩ := blocked (z:=z) hr
  exact hg _ (mem_union_left _ (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc,hu⟩,hi⟩)) h

end
end Flagship.Containers.Routing.Universality.Pivot
