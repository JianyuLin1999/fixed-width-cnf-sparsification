import PivotStars

/-!
# Counting overlaps between prescribed clique edge sets
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def complete (S : Finset (Fin n)) := powersetCard 2 S

theorem complete_pairs (S : Finset (Fin n)) : complete S ⊆ pairs n :=
  fun _ he => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩

theorem complete_inter (S T : Finset (Fin n)) :
    complete S ∩ complete T = complete (S ∩ T) := by
  ext E
  simp only [complete,mem_inter,mem_powersetCard,subset_inter_iff]
  tauto

theorem complete_size_of (hs : S.card = d) : (complete S).card = d.choose 2 := by
  rw [complete,card_powersetCard,hs]

theorem complete_loss (hs : S.card = d) (he : S ∩ T = U) :
    (complete S \ complete T).card = d.choose 2 - U.card.choose 2 := by
  have h := card_sdiff_add_card_inter (complete S) (complete T)
  rw [complete_inter,he,complete_size_of hs,complete_size_of (S:=U) rfl] at h
  omega

theorem overlap_range (hs : S.card = d) (ht : T.card = d) (hne : S ≠ T)
    (he : (complete S ∩ complete T).Nonempty) :
    2 ≤ (S ∩ T).card ∧ (S ∩ T).card < d := by
  rw [complete_inter] at he
  refine ⟨powersetCard_nonempty.mp he,?_⟩
  by_contra! h
  have h₁ := eq_of_subset_of_card_le (show S ∩ T ⊆ S from inter_subset_left) (hs.le.trans h)
  have h₂ := eq_of_subset_of_card_le (show S ∩ T ⊆ T from inter_subset_right) (ht.le.trans h)
  exact hne (h₁.symm.trans h₂)

def overlaps (d : ℕ) (T : Finset (Fin n)) :=
  T.powerset.filter (fun U => 2 ≤ U.card ∧ U.card < d)

theorem overlap_count (hd : U.card < d) (hs : H ⊆ layer n d) (T : Finset (Fin n)) :
    (H.filter (fun S => S ∩ T = U)).card ≤ n^(d-U.card) := by
  have h : H.filter (fun S => S ∩ T = U) ⊆ above d U := by
    intro S hS
    obtain ⟨hS,he⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hs hS,he ▸ inter_subset_left⟩
  refine (card_le_card h).trans ?_
  rw [above_card _ hd.le]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)

end
end Flagship.Containers.Routing.Universality.Pivot
