import WordCell

/-!
# Uniform test hypergraphs with a cheap cover
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def test (ι J : Type) [Fintype ι] [Fintype J] : Graph (ι → J) :=
  (univ.powersetCard (Fintype.card (ι × J))).filter fun E => holes E = ∅

theorem mem_test {A : Finset (ι → J)} :
    A ∈ test ι J ↔ A.card = Fintype.card (ι × J) ∧ holes A = ∅ := by
  simp [test,mem_powersetCard]

theorem hit_all {A : Finset (ι → J)} :
    holes A = ∅ ↔ ∀ e : ι × J, ∃ x ∈ A, x e.1 = e.2 := by
  simp [eq_empty_iff_forall_notMem,holes]

theorem of_hole {e : ι × J} {A : Finset (ι → J)} (ha : e ∈ holes A) :
    Legal (test ι J) A := by
  intro E he hs
  obtain ⟨x,hx,hy⟩ := hit_all.mp (mem_test.mp he).2 e
  exact disjoint_left.mp ((mem_holes _ _).mp ha) (mem_cell.mpr hy) (hs hx)

theorem of_small {A : Finset (ι → J)} (ha : A.card < Fintype.card (ι × J)) :
    Legal (test ι J) A := by
  intro E he hs
  exact ha.not_ge ((mem_test.mp he).1 ▸ card_le_card hs : Fintype.card (ι × J) ≤ A.card)

theorem legal_or {A : Finset (ι → J)} (ha : Legal (test ι J) A)
    (hh : holes A = ∅) : A.card < Fintype.card (ι × J) := by
  by_contra! h
  choose f hf he using hit_all.mp hh
  have hs : univ.image f ⊆ A := image_subset_iff.mpr fun e _ => hf e
  obtain ⟨E,hu,hl,hc⟩ := exists_subsuperset_card_eq hs (card_image_le.trans_eq card_univ) h
  have hj : holes E = ∅ :=
    hit_all.mpr fun e => ⟨f e,hu (mem_image_of_mem f (mem_univ e)),he e⟩
  exact ha E (mem_test.mpr ⟨hc,hj⟩) hl

theorem extend (hm : 2 ≤ Fintype.card ι)
    (hn : Fintype.card (ι × J) ≤ Fintype.card (ι → J))
    {A : Finset (ι → J)} (ha : A.card ≤ Fintype.card J) :
    ∃ E ∈ test ι J, A ⊆ E := by
  let B := univ.image (fun j : J => fun _ : ι => j)
  have hb : B.card ≤ Fintype.card J := card_image_le.trans_eq card_univ
  have hl : (A ∪ B).card ≤ Fintype.card (ι × J) := by
    rw [Fintype.card_prod]
    have := Nat.mul_le_mul_right (Fintype.card J) hm
    have := card_union_le A B
    omega
  obtain ⟨E,hu,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hl
    (hn.trans_eq card_univ.symm)
  have hj : holes E = ∅ := by
    refine hit_all.mpr fun e => ⟨fun _ => e.2,hu (mem_union_right _ ?_),rfl⟩
    exact mem_image_of_mem _ (mem_univ _)
  exact ⟨E,mem_test.mpr ⟨hc,hj⟩,subset_union_left.trans hu⟩

theorem cheap (hm : 2 ≤ Fintype.card ι)
    (hn : Fintype.card (ι × J) ≤ Fintype.card (ι → J))
    (e : ι × J) (q : ℝ) : ∃ G, Covers G (test ι J) ∧ bill q G = q * (cell e).card := by
  refine ⟨(cell e).image singleton,⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨x,hx,hy⟩ := hit_all.mp (mem_test.mp he).2 e
    exact ⟨{x},mem_image_of_mem _ (mem_cell.mpr hy),singleton_subset_iff.mpr hx⟩
  · intro F hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    refine ⟨singleton_nonempty x,extend hm hn ?_⟩
    rw [card_singleton]
    exact Fintype.card_pos_iff.mpr ⟨e.2⟩
  · rw [bill,price,sum_image (Finset.singleton_injective.injOn)]
    simp [mul_comm]

end
end Flagship.Containers.Routing.Sprinkle.Words
