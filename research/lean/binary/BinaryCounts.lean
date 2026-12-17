import BinaryTrim

/-!
# Literal counts on a set of clauses
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def hits (G : CNF n) (l : Fin n × Bool) : CNF n := G.filter (l ∈ ·)
def degree (G : CNF n) (l : Fin n × Bool) : ℕ := (hits G l).card

theorem hits_iff {l : Fin n × Bool} : c ∈ hits G l ↔ c ∈ G ∧ l ∈ c := mem_filter

theorem degree_mono (h : G ⊆ F) (l : Fin n × Bool) :
    degree G l ≤ degree F l := by
  apply card_le_card
  intro c hc
  exact hits_iff.mpr ⟨h (hits_iff.mp hc).1,(hits_iff.mp hc).2⟩

theorem sum_degrees (G : CNF n) (D : Clause n) :
    ∑ l ∈ D, degree G l = ∑ c ∈ G, (D.filter (· ∈ c)).card := by
  simp only [degree,hits,card_filter]
  exact sum_comm

theorem twice (hg : ∀ c ∈ G, c.card = 2) {D : Clause n}
    (hd : ∀ c ∈ G, c ⊆ D) :
    ∑ l ∈ D, degree G l = 2 * G.card := by
  rw [sum_degrees]
  calc
    _ = ∑ _c ∈ G, 2 := by
      refine sum_congr rfl fun c hc => ?_
      have he : D.filter (· ∈ c) = c := by
        ext l
        exact mem_filter.trans (and_iff_right_of_imp (fun hl => hd c hc hl))
      rw [he,hg c hc]
    _ = _ := by simp [Nat.mul_comm]

theorem twice_pairs (F : CNF n) (S : Set (Assignment n)) :
    (∑ i ∈ moving S, (degree (pairs F S) (i,true) + degree (pairs F S) (i,false))) =
    2 * (pairs F S).card := by
  have hh : ∀ c ∈ pairs F S, c ⊆ moving S ×ˢ (@univ Bool _) :=
    fun _ hc _ hl => mem_product.mpr ⟨pair_live hc hl, mem_univ _⟩
  rw [← twice (fun _ hc => pair_size hc) hh,sum_product]
  exact sum_congr rfl fun _ _ => by simp

theorem out_degree (F : CNF n) (S : Set (Assignment n)) (x : Assignment n)
    (l : Fin n × Bool) : degree (out F S x) l ≤ degree (pairs F S) l + 1 := by
  have h : (hits (units S x) l).card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc d hd
    obtain ⟨hc,hl⟩ := hits_iff.mp hc
    obtain ⟨hd,hm⟩ := hits_iff.mp hd
    obtain ⟨i,_,rfl⟩ := unit_iff.mp hc
    obtain ⟨j,_,rfl⟩ := unit_iff.mp hd
    rw [← mem_singleton.mp hl,← mem_singleton.mp hm]
  unfold degree hits out
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left h _)

end
end Flagship.Binary
