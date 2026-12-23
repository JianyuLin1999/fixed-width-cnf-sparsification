import BlockDeficit

/-!
# A local specification by single vertices and ordered pairs
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

structure Screen (V : Type*) [DecidableEq V] (k : ℕ) where
  root : Finset V
  alone : Finset V
  second : V → Finset V
  keep : V → Finset V
  size : root.card ≤ k
  sub : alone ⊆ root
  row : ∀ v ∈ root \ alone, (second v).card ≤ k ∧ v ∉ second v ∧ keep v ⊆ second v

namespace Screen
variable (L : Screen V k)

def support := L.root ∪ ((L.root \ L.alone).biUnion L.second)

def accepts (R : Finset V) :=
  ¬Disjoint L.root R ∧
  (∀ v ∈ L.root \ L.alone, ¬Disjoint (L.second v) R) ∧
  (Disjoint L.alone R → ∃ v ∈ L.root \ L.alone, v ∈ R ∧ ¬Disjoint (L.keep v) R)

def loss := k^2 - slots k L.root L.alone L.keep

theorem inside (hv : v ∈ L.root \ L.alone) : L.second v ⊆ L.support :=
  fun _ hu => mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hu⟩)

theorem cost_le : slots k L.root L.alone L.keep ≤ k^2 :=
  slots_le L.sub L.size fun v hv => (card_le_card (L.row v hv).2.2).trans (L.row v hv).1

theorem ignore (hv : v ∉ L.support) (hr : L.accepts R) : L.accepts (R.erase v) := by
  have hm (D : Finset V) (hs : D ⊆ L.support) (hd : ¬Disjoint D R) :
      ¬Disjoint D (R.erase v) := by
    obtain ⟨u,hu,h⟩ := not_disjoint_iff.mp hd
    exact not_disjoint_iff.mpr ⟨u,hu,mem_erase.mpr ⟨by rintro rfl;exact hv (hs hu),h⟩⟩
  refine ⟨hm _ subset_union_left hr.1,
    fun u hu => hm _ (L.inside hu) (hr.2.1 _ hu),fun hd => ?_⟩
  have h : Disjoint L.alone R := by
    by_contra h
    exact hm L.alone (L.sub.trans subset_union_left) h hd
  obtain ⟨u,hu,hu',ht⟩ := hr.2.2 h
  have hn : u ≠ v := by
    rintro rfl
    exact hv (mem_union_left _ (mem_sdiff.mp hu).1)
  exact ⟨u,hu,mem_erase.mpr ⟨hn,hu'⟩,hm _ ((L.row _ hu).2.2.trans (L.inside hu)) ht⟩

end Screen

end Stability

end
end Flagship.Containers.Routing.Transversal
