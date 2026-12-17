import WordBoundary

/-!
# Near full families meeting every cell have a short certificate
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable [AddGroup J] {A : Finset (ι → J)}

theorem augment (ha : holes A = ∅) {u v : ι → J} (hv : v ∈ A)
    {i : ι} (hi : ∀ l, l ≠ i → v l = u l)
    (hb : ∀ j ≠ (0:J), batchAt u j ∈ A) :
    ∃ B ⊆ A, B.card ≤ Fintype.card J + 1 ∧ holes B = ∅ := by
  obtain ⟨w,hw,hw'⟩ := hit_all.mp ha (i,u i)
  let C := (univ.erase (0:J)).image (batchAt u)
  have hc : C ⊆ A := image_subset_iff.mpr fun j hj => hb _ (mem_erase.mp hj).1
  let B := insert w (insert v C)
  refine ⟨B,insert_subset hw (insert_subset hv hc),?_,?_⟩
  · have h₁ : C.card ≤ Fintype.card J - 1 :=
      card_image_le.trans_eq (by rw [card_erase_of_mem (mem_univ _),card_univ])
    have h₂ : B.card ≤ (insert v C).card + 1 := card_insert_le _ _
    have h₃ := card_insert_le v C
    have h₄ : 0 < Fintype.card J := Fintype.card_pos
    omega
  · apply hit_all.mpr
    rintro ⟨l,b⟩
    change ∃ x ∈ B, x l = b
    by_cases h : u l = b
    · by_cases hl : l = i
      · subst l
        exact ⟨w,mem_insert_self _ _,hw'.trans h⟩
      · exact ⟨v,mem_insert_of_mem (mem_insert_self _ _),(hi l hl).trans h⟩
    · have hj : -u l + b ≠ 0 := by
        intro hj
        have ht := add_neg_cancel_left (u l) b
        rw [hj,add_zero] at ht
        exact h ht
      have hm : batchAt u (-u l+b) ∈ C :=
        mem_image_of_mem _ (mem_erase.mpr ⟨hj,mem_univ _⟩)
      exact ⟨_,mem_insert_of_mem (mem_insert_of_mem hm),add_neg_cancel_left _ _⟩

theorem saturation [Nonempty ι] (ha : holes A = ∅)
    (hn : Fintype.card J * (univ \ A).card ≤ Fintype.card (ι → J)) :
    ∃ B ⊆ A, B.card ≤ Fintype.card J + 1 ∧ holes B = ∅ := by
  by_cases h : ∃ x, univ.image (batchAt x) ⊆ A
  · obtain ⟨x,hx⟩ := h
    exact ⟨_,hx,card_image_le.trans (card_univ.le.trans (Nat.le_succ _)),exact_block x⟩
  push Not at h
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y,hy,_⟩ := hit_all.mp ha (i,0)
  obtain ⟨x,_,hx⟩ := not_subset.mp (h y)
  obtain ⟨u,hu,v,hv,l,hl⟩ := connected hx hy
  exact augment ha hv hl fun _ hj => all_other h hn hu hj

end
end Flagship.Containers.Routing.Sprinkle.Words
