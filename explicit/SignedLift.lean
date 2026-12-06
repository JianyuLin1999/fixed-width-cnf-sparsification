import SignedTests
namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def blocked (K : Finset (Finset V)) (r : ℕ) :=
  (level r).filter (fun e => ¬ avoids K e)

/-- Count the upper shadow of blocked r-sets, without assuming the original
supports themselves have exactly r vertices. -/
theorem lift_delete (K : Finset (Finset V)) (r : ℕ)
    (size : ∀ P∈K, P.card≤r) :
    (blocked K (r+1)).card ≤ (blocked K r).card * (Fintype.card V - r) := by
  classical
  let step := fun (d : Finset V) => (univ \ d).image (fun v=>insert v d)
  have sub : blocked K (r+1) ⊆ (blocked K r).biUnion step := by
    intro e he
    obtain ⟨hl,hK⟩ := mem_filter.mp he
    obtain ⟨P,hp,pe⟩ : ∃ P∈K,P⊆e := by simpa [avoids] using hK
    have ce := (mem_powersetCard.mp hl).2
    obtain ⟨d,pd,de,ds⟩ := exists_subsuperset_card_eq pe (size P hp) (by omega : r≤e.card)
    have dif : (e \ d).card=1 := by rw [card_sdiff_of_subset de,ce,ds]; omega
    obtain ⟨v,hv⟩ := card_eq_one.mp dif
    have ve : v∈e \ d := hv ▸ mem_singleton_self _
    have eq : insert v d=e := by
      have un := union_sdiff_of_subset de
      rw [hv,union_singleton] at un
      exact un
    apply mem_biUnion.mpr
    refine ⟨d,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ds⟩,fun av=>av P hp pd⟩,?_⟩
    exact mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ve).2⟩,eq⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    (∑ d∈blocked K r,(step d).card) ≤ ∑ _d∈blocked K r,(Fintype.card V - r) := by
      apply sum_le_sum
      intro d hd
      have cd := (mem_powersetCard.mp (mem_filter.mp hd).1).2
      exact card_image_le.trans_eq (by rw [card_sdiff_of_subset (subset_univ d),card_univ,cd])
    _ = _ := by simp

theorem lift_fraction (K : Finset (Finset V)) (r : ℕ) (size : ∀ P∈K,P.card≤r)
    (room : r < Fintype.card V)
    (good : (level (V:=V) (r+1)).card ≤ 24*(blocked K (r+1)).card) :
    (level (V:=V) r).card ≤ 24*(r+1)*(blocked K r).card := by
  let h := Fintype.card V
  have lift := lift_delete K r size
  have id := Nat.choose_succ_right_eq (Fintype.card V) r
  simp only [level,card_powersetCard, card_univ] at good ⊢
  apply Nat.le_of_mul_le_mul_right (c:=Fintype.card V-r) ?_ (by omega)
  nlinarith only [id,Nat.mul_le_mul_right (r+1) good,
    Nat.mul_le_mul_left (24*(r+1)) lift]
#print axioms lift_fraction
end ExplicitCNF.Signed
