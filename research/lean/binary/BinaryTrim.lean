import BinaryRegion

/-!
# Recording a region by units and surviving binary clauses
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem Region.complete (hs : Region F S) (hw : width 2 F) {x y : Assignment n}
    (hx : x ∈ S) (hy : y ∈ sol (pairs F S)) (h : ∀ i, i ∉ moving S → y i = x i) :
    y ∈ S := by
  refine hs.full hx ?_ h
  intro c hc
  by_contra! hbad
  have get : ∀ l ∈ c, ∃ z ∈ S, z l.1 = y l.1 := by
    intro l hl
    by_cases hv : l.1 ∈ moving S
    · exact moves.mp hv _
    · exact ⟨x,hx,(h _ hv).symm⟩
  have var : ∀ l ∈ c, ∀ z ∈ S, z l.1 = l.2 → l.1 ∈ moving S := by
    intro l hl z hz he
    by_contra hn
    exact hbad l hl (((h _ hn).trans (frozen hx hz hn)).trans he)
  obtain ⟨l,hl,he⟩ := hs.sound hx c hc
  obtain ⟨z,hz,hze⟩ := get l hl
  obtain ⟨a,ha,hae⟩ := hs.sound hz c hc
  have hn : l.1 ≠ a.1 := by
    intro heq
    rw [heq] at hze
    exact hbad a ha (hze.symm.trans hae)
  have hpair : ({l,a} : Clause n) = c := by
    refine eq_of_subset_of_card_le (insert_subset hl (singleton_subset_iff.mpr ha)) ?_
    rw [card_eq_two.mpr ⟨l,a,fun heq => hn (congrArg Prod.fst heq),rfl⟩]
    exact hw c hc
  have hin : c ∈ pairs F S := mem_filter.mpr
    ⟨hc,l.1,var l hl x hx he,a.1,var a ha z hz hae,hn,l.2,a.2,hpair.symm⟩
  obtain ⟨j,hj,hje⟩ := hy c hin
  exact hbad j hj hje

def units (S : Set (Assignment n)) (x : Assignment n) : CNF n :=
  (moving S)ᶜ.image fun i => {(i, x i)}

theorem unit_iff {x : Assignment n} : c ∈ units S x ↔
    ∃ i ∉ moving S, ({(i,x i)} : Clause n) = c := by simp [units]

def out (F : CNF n) (S : Set (Assignment n)) (x : Assignment n) :=
  pairs F S ∪ units S x

theorem Region.exact (hs : Region F S) (hw : width 2 F)
    {x : Assignment n} (hx : x ∈ S) : sol (out F S x) = S := by
  apply Set.Subset.antisymm
  · intro y hy
    apply hs.complete hw hx (fun _ hc => hy _ (mem_union_left _ hc))
    intro i hi
    obtain ⟨l,hl,he⟩ := hy _ (mem_union_right _ (unit_iff.mpr ⟨i,hi,rfl⟩))
    rw [mem_singleton.mp hl] at he
    exact he
  intro y hy c hc
  rcases mem_union.mp hc with hf | hu
  · exact hs.sound hy c (mem_filter.mp hf).1
  obtain ⟨i,hi,rfl⟩ := unit_iff.mp hu
  exact ⟨(i,x i),mem_singleton_self _,frozen hy hx hi⟩

theorem out_width (F : CNF n) (S : Set (Assignment n)) (x : Assignment n) :
    width 2 (out F S x) := by
  intro c hc
  rcases mem_union.mp hc with hf|hu
  · exact (pair_size hf).le
  obtain ⟨i,_,rfl⟩ := unit_iff.mp hu
  simp

theorem out_card (F : CNF n) (S : Set (Assignment n)) (x : Assignment n) :
    (out F S x).card ≤ (pairs F S).card + n := by
  have h : (units S x).card ≤ n := card_image_le.trans
    ((card_le_univ _).trans_eq (Fintype.card_fin n))
  exact (card_union_le _ _).trans (Nat.add_le_add_left h _)

end
end Flagship.Binary
