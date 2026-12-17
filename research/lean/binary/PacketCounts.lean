import PacketLetters

/-!
# Size, point multiplicity and the large-set test
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

theorem Base.letter_size (ha : Base Z D e t u a) (b : Fin M) :
    (letters D Z e b).card ≤ p*(D.card*p) := by
  have hl : (letters D Z e b).card ≤ ((Z b).biUnion (packet D)).card := by
    apply card_le_card_of_injOn e _ ha.embed.injOn
    exact fun v hv => mem_biUnion.mpr (letter_mem.mp hv)
  exact hl.trans ((card_biUnion_le_card_mul _ _ _ (fun z _ => packet_size D z)).trans
    (Nat.mul_le_mul_right _ (ha.size b)))

theorem Base.point (ha : Base Z D e t u a) (v : Fin h) :
    (univ.filter fun b => v ∈ letters D Z e b).card ≤ D.card*p*a := by
  let f := fun z => univ.filter fun b => z ∈ Z b
  have hc : (univ.filter fun b => v ∈ letters D Z e b) ⊆ (packet D (e v)).biUnion f := by
    intro b hb
    obtain ⟨z,hz,hv⟩ := letter_mem.mp (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨z,packet_comm.mp hv,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  exact (card_le_card hc).trans ((card_biUnion_le_card_mul _ f _ (fun z _ => ha.single z)).trans
    (Nat.mul_le_mul_right _ (packet_size ..)))

theorem Base.avoid (ha : Base Z D e t u a) (hs : h ≤ t*A.card) :
    (avoids (letters D Z e) A).card ≤ p^K := by
  let T := univ.filter fun z => ∀ v ∈ A, e v ∉ packet D z
  refine le_trans (card_le_card ?_) (ha.short T (ha.mix.missing ha.embed hs ?_))
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun v hv hh => disjoint_left.mp (mem_filter.mp hb).2 hv
      (letter_mem.mpr ⟨z,hz,hh⟩)
  exact fun z hz => (mem_filter.mp hz).2

def crossingList (Z : Fin M → Finset (Point p K)) (S : Finset (Point p K))
    (T : Point p K → Finset (Point p K)) :=
  S.biUnion fun z => (T z).biUnion fun y => univ.filter fun b => z ≠ y ∧ z ∈ Z b ∧ y ∈ Z b

omit [Fact p.Prime] in
theorem crossing_mem {S : Finset (Point p K)} {T : Point p K → Finset (Point p K)}
    {b : Fin M} : b ∈ crossingList Z S T ↔
    ∃ z ∈ S, ∃ y ∈ T z, z ≠ y ∧ z ∈ Z b ∧ y ∈ Z b := by
  simp only [crossingList,mem_biUnion,mem_filter,mem_univ,true_and]

omit [Fact p.Prime] in
theorem Base.cross (ha : Base Z D e t u a)
    {S : Finset (Point p K)} {T : Point p K → Finset (Point p K)}
    (hs : S.card ≤ r) (ht : ∀ z, (T z).card ≤ r) : (crossingList Z S T).card ≤ r^2 := by
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul_right r hs)
  apply card_biUnion_le_card_mul
  intro z _
  refine le_trans ?_ ((mul_one (T z).card).le.trans (ht z))
  apply card_biUnion_le_card_mul
  intro y _
  by_cases he : z = y
  · simp [he]
  exact le_trans (card_le_card (fun b hb =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.2⟩)) (ha.pair z y he)


end
end Flagship.Folded
