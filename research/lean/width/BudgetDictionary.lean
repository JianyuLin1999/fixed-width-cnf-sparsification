import DenseCompiler

/-!
# A common finite dictionary for bounded witnesses

The alphabet accounts only for witnesses that remain after pruning.
The same dictionary, at zero budget, contains every uniquely witnessed
binary projection.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X A : Type} [Fintype X] {F : CNF (X ⊕ A)} {n w p a : ℕ}

def book (X : Type) [Fintype X] (a w p : ℕ) :=
  dictionary X (min a (p-1)) w p

theorem book_mem (hw : Width F w) (hp : F.card ≤ p)
    (ha : (active F).card ≤ a) :
    Proj F ∈ book X a w p := by
  unfold book
  rcases le_total a (p-1) with h|h
  · rw [min_eq_left h]
    exact in_dictionary F hw hp ha
  rw [min_eq_right h]
  exact in_dictionary_pruned F hw hp

theorem bounded_mem [Fintype A] (hw : Width F w) (hp : F.card ≤ p)
    (ha : Fintype.card A ≤ a) :
    Proj F ∈ book X a w p :=
  book_mem hw hp (card_le_univ _ |>.trans ha)

theorem Realizes.mem {H : CNF X} (h : Realizes H w a p) :
    {x | Sat H x} ∈ book X a w p := by
  obtain ⟨Y,hY,G,ha,hp,hw,he,_⟩ := h
  rw [← he]
  exact bounded_mem hw hp ha

theorem binary_mem (hw : Width F 2) (hp : F.card ≤ p)
    (hu : Projected.Unique F) : Proj F ∈ book X 0 2 p := by
  obtain ⟨H,hH,hs,he⟩ := eliminate_unique hw hu
  rw [show Proj F = {x | Sat H x} from Set.ext fun x => (he x).symm]
  exact ((unchanged hH 0).more le_rfl (hs.trans hp)).mem

theorem book_card (X : Type) [Fintype X] (a w p : ℕ) :
    (book X a w p).card ≤ B (B ((Fintype.card X+min a (p-1))*2) w) p :=
  dictionary_card _ _ _ _

end
end Flagship.Grouping
