import AxisSkin

/-!
# A subfamily with nested traces can use at most two centers in a row
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


theorem misses (x : Board I B) (i : I) (h : a ≠ b) (ha : a ≠ c) (hb : b ≠ c) :
    ¬ edge x i a ∩ edge x i b ⊆ edge x i a ∩ edge x i c := by
  intro hs
  have hc := (edge_mem.mp (mem_inter.mp (hs (from_symbol h x i))).2).2
  rw [update_self,fixed,mem_insert,mem_singleton] at hc
  exact hc.elim (Ne.symm ha) (Ne.symm hb)

theorem at_most_two (hc : ChainOnEdges A) (x : Board I B) (i : I) :
    (row x i ∩ A).card ≤ 2 := by
  let T := univ.filter fun a => edge x i a ∈ A
  have hh : row x i ∩ A ⊆ T.image (edge x i) := by
    intro E he
    obtain ⟨he,he'⟩ := mem_inter.mp he
    obtain ⟨a,rfl⟩ := in_row.mp he
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,he'⟩,rfl⟩
  apply (card_le_card hh).trans
  apply card_image_le.trans
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := two_lt_card.mp h
  have hu := hc _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc').2
    (by rw [overlap_card hab]; decide) (by rw [overlap_card hac]; decide)
  exact hu.elim (misses x i hab hac hbc) (misses x i hac hab hbc.symm)

theorem ratio_count (hk : 3 ≤ Fintype.card B) (hA : A ⊆ family I B) (hc : ChainOnEdges A) :
    A.card * Fintype.card B ≤ 2*(family I B).card := by
  have hn : (family I B).card = (rows I B).card * Fintype.card B := by
    rw [family,card_biUnion (disjoint_rows hk)]
    have he (R : Graph (Board I B)) (hr : R ∈ rows I B) : (id R).card = Fintype.card B := by
      obtain ⟨x,i,rfl⟩ := row_mem.mp hr
      exact row_card hk x i
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
  have hsub : A ⊆ (rows I B).biUnion fun R => R ∩ A := by
    intro E he
    obtain ⟨R,hR,hE⟩ := mem_biUnion.mp (hA he)
    exact mem_biUnion.mpr ⟨R,hR,mem_inter.mpr ⟨hE,he⟩⟩
  have hle : A.card ≤ (rows I B).card * 2 := by
    apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro R hr
    obtain ⟨x,i,rfl⟩ := row_mem.mp hr
    exact at_most_two hc x i
  rw [hn,←mul_assoc,mul_comm 2]
  exact Nat.mul_le_mul_right _ hle

end
end Flagship.Containers.Routing.Cross.Axis
