import TilingCell
import OverlapEntropy

/-!
# From a tiling of words to an exact disjoint partition by signed CNFs
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}

def Fits (p : Fin t → Cell b) (w : Pattern t b) := ∀ u, (p u).accepts (w u)
def gain (p : Fin t → Cell b) := ∑ u, (p u).gain
def piece (p : Fin t → Cell b) : CNF (t*b) := univ.biUnion fun u => (p u).write u

structure Tiling (g : ι → Fin t → Cell b) (s : ℕ) : Prop where
  cover : ∀ w, ∃! i, Fits (g i) w
  saving : ∀ i, s ≤ gain (g i)

variable {p : Fin t → Cell b}

theorem piece_test : A ∈ sol (piece p) ↔ ∀ u, A ∈ sol ((p u).write u) := by
  constructor
  · intro h u c hc
    exact h _ (mem_biUnion.mpr ⟨u,mem_univ _,hc⟩)
  intro h c hc
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
  exact h i _ hi

theorem piece_fits : read w ∈ sol (piece p) ↔ Fits p w := by
  rw [piece_test]
  exact forall_congr' fun u => Cell.read_iff u _

theorem piece_safe (p : Fin t → Cell b) : sol (piece p) ⊆ sol (blocks t b) := by
  apply sound_of_words
  intro u a d had A ha
  exact Cell.sound (piece_test.mp ha u) _ _ had

theorem piece_budget (p : Fin t → Cell b) : (piece p).card + gain p ≤ t*b := by
  refine (Nat.add_le_add_right
    (card_biUnion_le (s:=univ) (t:=fun u => (p u).write u)) _).trans ?_
  rw [gain, ←sum_add_distrib]
  exact (sum_le_sum (fun u _ => Cell.budget u (p u))).trans (by simp)

theorem piece_width (p : Fin t → Cell b) : width 2 (piece p) := by
  intro c hc
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hc
  exact Cell.narrow _ _ _ hu

theorem Tiling.assembly [Fintype ι] (ht : Tiling g s) :
    ∃ C : Fin (Fintype.card ι) → CNF (t*b), Scheme C s ∧ Bounded C 1 := by
  let e := (Fintype.equivFin ι).symm
  let C := fun i => piece (g (e i))
  refine ⟨C,⟨?_, fun i => piece_width _, fun i =>
    (Nat.add_le_add_left (ht.saving (e i)) _).trans (piece_budget _)⟩,fun A => ?_⟩
  · ext A
    constructor
    · rintro ⟨i,hi⟩
      exact piece_safe _ hi
    intro ha
    obtain ⟨w,rfl⟩ := encode ha
    obtain ⟨i,hi,_⟩ := ht.cover w
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,piece_fits.mpr hi⟩
  have hn : load C A ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    obtain ⟨w,rfl⟩ := encode (piece_safe _ h₁)
    exact e.injective ((ht.cover w).unique (piece_fits.mp h₁) (piece_fits.mp h₂))
  exact_mod_cast hn

theorem Tiling.partition [Fintype ι] (ht : Tiling g s) : 1 ∈ prices t b s :=
  ⟨_,ht.assembly⟩

end
end Flagship.Binary.Multiplicity.Boxes
