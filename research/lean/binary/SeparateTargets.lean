import LetterFrequency

/-!
# Grouping small inverse images into disjoint classes of queries
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


variable {X : Type} [DecidableEq X] {A : Finset (Fin h)} {f : Fin h → X}

theorem slab (hp : 0 < p) (hc : p ≤ A.card)
    (hb : ∀ y, ((A.filter (fun x => f x = y)).card:ℝ) < p) :
    ∃ E ⊆ A, p ≤ E.card ∧ (E.card:ℝ) < 2*p ∧
      Disjoint (E.image f) ((A \ E).image f) := by
  let take := fun B : Finset X => A.filter fun x => f x ∈ B
  let choices := (A.image f).powerset.filter fun D => p ≤ (take D).card
  have hx : take (A.image f) = A := filter_true_of_mem
    (fun v hv => mem_image.mpr ⟨v,hv,rfl⟩)
  have hu : A.image f ∈ choices := mem_filter.mpr ⟨mem_powerset_self _,by rwa [hx]⟩
  obtain ⟨D,hd,hmin⟩ := exists_min_image choices card ⟨_,hu⟩
  obtain ⟨hD,hm⟩ := mem_filter.mp hd
  refine ⟨take D,filter_subset _ _,hm,?_,?_⟩
  · have hn : (take D).Nonempty := card_pos.mp (Nat.cast_pos.mp (hp.trans_le hm))
    obtain ⟨v,hv⟩ := hn
    have hmem := (mem_filter.mp hv).2
    have hs : ((take (D.erase (f v))).card:ℝ) < p := by
      by_contra! h
      exact not_le.mpr (card_erase_lt_of_mem hmem)
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr
          ((erase_subset _ _).trans (mem_powerset.mp hD)),h⟩))
    have hsub : take D ⊆ take (D.erase (f v)) ∪ A.filter (fun x => f x = f v) := by
      intro x hx
      obtain ⟨ha,hd⟩ := mem_filter.mp hx
      by_cases he : f x = f v
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,he⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨ha,mem_erase.mpr ⟨he,hd⟩⟩)
    have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hi
    linarith only [hi,hs,hb (f v)]
  · apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,he⟩ := mem_image.mp hz
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,he.symm ▸ (mem_filter.mp hv).2⟩)

theorem Regular.avoid_bound (hy : Regular Y N a ρ) (hc : ρ*h ≤ A.card) :
    (avoids Y A).card ≤ 4*h := by
  have hh := hy.hits A hc
  rw [← freq_card] at hh
  exact hh

def outputs (Y : Alphabet h M) (f : Fin h → X) (A : Finset (Fin h)) (u : Fin M) :=
  (A ∩ Y u).image f

theorem Regular.group (hy : Regular Y N a ρ) (hp : 0 < ρ*h)
    (hc : 2*T*(ρ*h) ≤ (A.card:ℝ)) (hb : ∀ y, ((A.filter (fun x => f x = y)).card:ℝ) < ρ*h) :
    ∃ R : Finset (Fin M), R.card ≤ 4*h*T ∧ ∀ u ∉ R, T ≤ (outputs Y f A u).card := by
  induction T generalizing A with
  | zero => exact ⟨∅,by simp⟩
  | succ t ih =>
    push_cast at hc
    have ht : 0 ≤ (t:ℝ)*(ρ*h) := by positivity
    obtain ⟨D,hd,h₁,h₂,hs⟩ := slab hp (by linarith) hb
    have hc' : 2*t*(ρ*h) ≤ ((A \ D).card:ℝ) := by
      have he := Nat.cast_add (R:=ℝ) (A \ D).card D.card
      rw [card_sdiff_add_card_eq_card hd] at he
      linarith
    obtain ⟨R,hr,hh⟩ := ih hc' (fun y => lt_of_le_of_lt
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))) (hb y))
    refine ⟨R ∪ avoids Y D, (card_union_le _ _).trans ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact Nat.add_le_add hr (hy.avoid_bound h₁)
    intro u hu
    have hu' : ¬ Disjoint D (Y u) := fun h => hu (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨v,hv,hyv⟩ := not_disjoint_iff.mp hu'
    have hv' : f v ∉ outputs Y f (A \ D) u := by
      exact fun h => disjoint_left.mp hs (mem_image_of_mem _ hv)
        (image_mono f inter_subset_left h)
    have hsub : insert (f v) (outputs Y f (A \ D) u) ⊆ outputs Y f A u :=
      insert_subset (mem_image_of_mem _ (mem_inter.mpr ⟨hd hv,hyv⟩))
        (image_mono f (inter_subset_inter sdiff_subset (Subset.refl _)))
    have hi := card_le_card hsub
    rw [card_insert_of_notMem hv'] at hi
    exact le_trans (Nat.succ_le_succ (hh u (fun h => hu (mem_union_left _ h)))) hi

end
end Flagship.Binary
