import ShallowPetals

/-!
# An antichain with a full set of expensive subtests
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


namespace Example
variable {F G : Finset (ℕ × ℕ)}

def root (n : ℕ) := (range n).image fun i => ((0:ℕ),i)

theorem size (n : ℕ) : (root n).card = n := by
  rw [root,card_image_of_injective _ (fun i j h => congrArg Prod.snd h),card_range]

def pieces (n : ℕ) := (root n).powerset.filter fun F => F.Nonempty ∧ F.card < n

def edge (F : Finset (ℕ × ℕ)) (i : ℕ) := insert (F.card,i) F

def fan (n m : ℕ) := insert (root n) ((pieces n).biUnion fun F => (range m).image (edge F))

def board (n m : ℕ) := (fan n m).biUnion id

theorem part : F ∈ pieces n ↔ F ⊆ root n ∧ F.Nonempty ∧ F.card < n := by
  rw [pieces,mem_filter,mem_powerset]

theorem cases : G ∈ fan n m ↔ G = root n ∨ ∃ F ∈ pieces n, ∃ i < m, edge F i = G := by
  simp only [fan,mem_insert,mem_biUnion,mem_image,mem_range]

theorem outside (hf : F ∈ pieces n) (i : ℕ) : (F.card,i) ∉ root n := by
  intro h
  obtain ⟨_,_,he⟩ := mem_image.mp h
  have ht : 0 = F.card := congrArg Prod.fst he
  exact (card_pos.mpr (part.mp hf).2.1).ne ht

theorem length (hf : F ∈ pieces n) (i : ℕ) : (edge F i).card = F.card+1 := by
  exact card_insert_of_notMem (fun h => outside hf i ((part.mp hf).1 h))

theorem rank (hn : 0 < n) (m : ℕ) : ranked (fan n m) (board n m) n := by
  intro E he
  have hw : E ⊆ board n m := fun v hv => mem_biUnion.mpr ⟨E,he,hv⟩
  refine ⟨?_,hw,?_⟩
  · rcases cases.mp he with rfl | ⟨F,_,i,_,rfl⟩
    · exact card_pos.mp (by rwa [size])
    exact insert_nonempty _ _
  · rcases cases.mp he with rfl | ⟨F,hf,i,_,rfl⟩
    · exact (size _).le
    rw [length hf]
    exact (part.mp hf).2.2

end Example

end
end Flagship.Containers.Routing.Traces
