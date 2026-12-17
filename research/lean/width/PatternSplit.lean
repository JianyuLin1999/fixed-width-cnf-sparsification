import PatternLinks

/-!
# Splitting finite sets with exact integer overhead

A loss of at most p-1 vacant positions suffices at every column in each
group. The same construction supplies the initial groups of signed rows.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} {p u : ℕ}

structure Chunks (S : Finset X) (p : ℕ) (A : Finset (Finset X)) : Prop where
  size : p*A.card ≤ S.card+(p-1)
  fits : ∀ U ∈ A, U ⊆ S ∧ U.card ≤ p
  spans : ∀ x ∈ S, ∃ U ∈ A, x ∈ U

theorem split_rows (hp : 0 < p) (S : Finset X) : ∃ A, Chunks S p A := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card < p
    · by_cases he : S = ∅
      · subst S
        exact ⟨∅,by constructor <;> simp⟩
      have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      refine ⟨{S},?_,?_,?_⟩
      · rw [card_singleton,mul_one]
        omega
      · intro U hu
        rw [mem_singleton.mp hu]
        exact ⟨Subset.rfl,h.le⟩
      exact fun x hx => ⟨S,mem_singleton_self _,hx⟩
    obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr (le_of_not_gt h)
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
    have hcard := card_sdiff_of_subset hs
    obtain ⟨A,hA⟩ := ih (S \ U) (ssubset_iff_of_subset sdiff_subset |>.mpr
      (by obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
          exact ⟨x,hs hx,fun ht => (mem_sdiff.mp ht).2 hx⟩))
    refine ⟨insert U A,?_,?_,?_⟩
    · apply (Nat.mul_le_mul_left _ (card_insert_le _ _)).trans
      rw [Nat.mul_add,Nat.mul_one]
      have hh := hA.size
      omega
    · intro T ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ⟨hs,he.le⟩
      obtain ⟨hl,hp⟩ := hA.fits T ht
      exact ⟨hl.trans sdiff_subset,hp⟩
    intro x hx
    by_cases hx' : x ∈ U
    · exact ⟨U,mem_insert_self _ _,hx'⟩
    obtain ⟨T,ht,hx⟩ := hA.spans x (mem_sdiff.mpr ⟨hx,hx'⟩)
    exact ⟨T,mem_insert_of_mem ht,hx⟩

theorem chunks_card {S : Finset X} {A : Finset (Finset X)} (h : Chunks S p A) (hp : 0 < p) :
    A.card ≤ (S.card+(p-1))/p :=
  (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact h.size)

theorem B_mono {n m : ℕ} (h : n ≤ m) (p : ℕ) : B n p ≤ B m p :=
  sum_le_sum fun _ _ => Nat.choose_le_choose _ h

def library (A : Finset (Clause X)) (p : ℕ) : Library X where
  words := A.biUnion fun C => small C p
  closed := by
    intro S hs T ht
    obtain ⟨C,hc,hs⟩ := mem_biUnion.mp hs
    obtain ⟨hu,hp⟩ := mem_small.mp hs
    exact mem_biUnion.mpr ⟨C,hc,mem_small.mpr ⟨ht.trans hu,(card_le_card ht).trans hp⟩⟩

theorem library_count (A : Finset (Clause X)) (h : ∀ C ∈ A, C.card ≤ u) (p : ℕ) :
    (library A p).words.card ≤ A.card*B u p := by
  apply card_biUnion_le_card_mul
  intro C hc
  rw [card_small]
  exact B_mono (h C hc) p

end
end Flagship.Grouping
