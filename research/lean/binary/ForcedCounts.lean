import BinaryCounts

/-!
# A false literal costs as many live coordinates as its degree
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem forced_hit (hs : Region F S) {x : Assignment n} (hx : x ∈ splitAt S i (!b₁))
    (hc : c ∈ hits (pairs F S) (i,b₁)) :
    ∃ j ∈ moving S \ moving (splitAt S i (!b₁)), c = {(i,b₁),(j,x j)} := by
  obtain ⟨hp,hh⟩ := hits_iff.mp hc
  have ht : ∀ y ∈ splitAt S i (!b₁), ∃ l ∈ c, y l.1 = l.2 :=
    fun _ hy => hs.sound hy.1 c (mem_filter.mp hp).1
  obtain ⟨⟨j,b⟩,hj,he⟩ := ht x hx
  change x j = b at he
  subst b
  have hne : (i,b₁) ≠ (j,x j) := by
    rintro h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact (Bool.not_eq_self b₁).mp ((hx.2.symm).trans he.symm)
  have hc' : c = {(i,b₁),(j,x j)} := by
    refine (eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr hj)) ?_).symm
    rw [pair_size hp,card_eq_two.mpr ⟨_,_,hne,rfl⟩]
  refine ⟨j,mem_sdiff.mpr ⟨pair_live hp hj,?_⟩,hc'⟩
  intro h
  obtain ⟨y,hy,hy'⟩ := moves.mp h (!(x j))
  obtain ⟨l,hl,hye⟩ := ht y hy
  rw [hc'] at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact (Bool.not_eq_self b₁).mp (hy.2.symm.trans hye)
  · exact (Bool.not_eq_self (x j)).mp (hy'.symm.trans hye)

theorem drop (hs : Region F S) (hi : i ∈ moving S) (b : Bool) :
    (moving (splitAt S i (!b))).card + degree (pairs F S) (i,b) ≤ (moving S).card := by
  let U := moving (splitAt S i (!b))
  have hu : U ⊆ moving S := moving_mono (split_subset S i (!b))
  obtain ⟨x,hx⟩ := (hs.branch hi (!b)).present
  have hl : hits (pairs F S) (i,b) ⊆ ((moving S) \ U).image
      (fun j => ({(i,b),(j,x j)} : Clause n)) := by
    intro c hc
    obtain ⟨j,hj,he⟩ := forced_hit hs hx hc
    exact mem_image.mpr ⟨j,hj,he.symm⟩
  have h := (card_le_card hl).trans card_image_le
  rw [card_sdiff_of_subset hu] at h
  have hv := card_le_card hu
  change U.card + _ ≤ _
  unfold degree
  omega

end
end Flagship.Binary
