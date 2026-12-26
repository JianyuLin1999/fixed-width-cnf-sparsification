import PivotEraseFamily

/-!
# The decreasing event for an ordered difference
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

abbrev Record (V : Type u) := V × Finset V × Finset V

variable [DecidableEq V]

def indexOf (G : Graph V) (E : Finset V) : ℕ :=
  if h : E ∈ G then (G.equivFin ⟨E,h⟩).val else G.card

theorem index_inj (he : E ∈ G) (hu : U ∈ G) (hh : indexOf G E = indexOf G U) : E = U := by
  rw [indexOf,indexOf,dif_pos he,dif_pos hu] at hh
  exact congrArg Subtype.val (G.equivFin.injective (Fin.ext hh))

def records (W : Finset V) (G : Graph V) (k : ℕ) : Finset (Record V) :=
  (W ×ˢ W.powerset ×ˢ G).filter (fun d => d.1 ∈ d.2.1 ∧ d.2.1 ⊆ d.2.2 ∧ k/2 < d.2.1.card)

theorem record_iff :
    (i,F,E) ∈ records W G k ↔ i ∈ W ∧ F ⊆ W ∧ E ∈ G ∧ i ∈ F ∧ F ⊆ E ∧ k/2 < F.card := by
  simp only [records,mem_filter,mem_product,mem_powerset,and_assoc]

def valid (G : Graph V) (F E X : Finset V) : Prop :=
  (∀ D ∈ G, D ⊆ X ∪ F → F ⊆ D) ∧
  (∀ D ∈ G, F ⊆ D → D \ F ⊆ X → indexOf G E ≤ indexOf G D)

theorem valid_mono (hh : valid G F E Y) (hx : X ⊆ Y) : valid G F E X :=
  ⟨fun _ hm hs => hh.1 _ hm (hs.trans (union_subset_union hx Subset.rfl)),
    fun _ hm hs hz => hh.2 _ hm hs (hz.trans hx)⟩

def test (G : Graph V) (F E X : Finset V) : ℝ :=
  if valid G F E ((E \ F) ∪ (X \ F)) then 1 else 0

theorem test_decreasing (G : Graph V) (F E W : Finset V) :
    Decreases W (test G F E) := by
  constructor
  · intro X _
    unfold test; split <;> norm_num
  intro X Y hxy _
  unfold test
  split
  next h =>
    rw [if_pos (valid_mono h (union_subset_union Subset.rfl (sdiff_subset_sdiff_left F hxy)))]
  split <;> norm_num

theorem test_ignore (hs : S ⊆ E) (G : Graph V) (F X : Finset V) :
    test G F E (S ∪ X) = test G F E X := by
  have he : (E \ F) ∪ ((S ∪ X) \ F) = (E \ F) ∪ (X \ F) := by
    ext j
    simp only [mem_union,mem_sdiff]
    have : j ∈ S → j ∈ E := fun h => hs h
    tauto
  unfold test
  rw [he]

end
end Flagship.Containers.Routing.Erasure
