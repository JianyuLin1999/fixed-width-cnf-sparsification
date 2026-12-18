import OverlapTileWords
import OverlapBalance

/-!
# Products of the block pieces and their clause counts
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

structure Palette (b k : ℕ) where
  left : Fin k → Fin b
  right : Fin k → Fin b
  diff : ∀ i, left i ≠ right i

namespace Palette
variable (P : Palette b k) (r : Word t k) (w : Pattern t b)

def build : CNF (t*b) := univ.biUnion fun u =>
  tile u (P.left (r u)) (P.right (r u)) (w u)

def blanks (w : Pattern t b) := (univ.filter fun u => w u = none).card

def regular := ∀ u, w u ≠ some (P.left (r u)) ∧ w u ≠ some (P.right (r u))

def pick : Pattern t b := fun u => assign (P.left (r u)) (P.right (r u)) (w u)

theorem picks : P.regular r (P.pick r w) := by
  intro u
  unfold pick assign
  split <;> grind

theorem size : (P.build r w).card + blanks w ≤ t*b := by
  have hh := card_biUnion_le (s:=univ)
    (t:=fun u => tile u (P.left (r u)) (P.right (r u)) (w u))
  unfold build blanks
  refine (Nat.add_le_add_right hh _).trans ?_
  have hn : ((univ.filter fun u => w u = none).card : ℕ) =
      ∑ u, if w u = none then 1 else 0 := by simp
  rw [hn, ←sum_add_distrib]
  exact (sum_le_sum (fun u _ => tile_size u (P.diff (r u)) (w u))).trans (by simp)

theorem binary : width 2 (P.build r w) := by
  intro c hc
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
  exact tile_width _ _ _ _ c hi

theorem test (A : Assignment (t*b)) :
    A ∈ sol (P.build r w) ↔
    ∀ u, A ∈ sol (tile u (P.left (r u)) (P.right (r u)) (w u)) := by
  constructor
  · intro h u c hc
    exact h _ (mem_biUnion.mpr ⟨u,mem_univ _,hc⟩)
  intro h c hc
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
  exact h i _ hi

theorem safe : sol (P.build r w) ⊆ sol (blocks t b) := by
  apply sound_of_words
  intro u a d had A ha
  exact tile_ok ((P.test r w A).mp ha u) _ _ had

theorem decoder (h : P.regular r w) (w' : Pattern t b) :
    read w' ∈ sol (P.build r w) ↔ w = P.pick r w' := by
  rw [P.test,funext_iff]
  exact forall_congr' fun u => tile_word (P.diff (r u)) (h u)
end Palette

end
end Flagship.Binary.Multiplicity
