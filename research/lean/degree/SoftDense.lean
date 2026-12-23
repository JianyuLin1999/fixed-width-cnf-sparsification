import SoftDiscard

/-!
# Placing an obstruction in every half of a dense system
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

open Cross.Dense

def HalfWitness (H : Graph V) (W : Finset V) (q b : ℝ) (n : ℕ) : Prop :=
  ∀ S ⊆ W, W.card ≤ 2*S.card → ∃ A ⊆ induced H S, Witness A q b n

/-- Even allowing a separate budget for whole edges, hitting all witnesses is expensive. -/
def Resistant (H : Graph V) (q b : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∀ C : Graph V, (∀ P ∈ C, 2 ≤ P.card) → bill q C ≤ (↑(2*n^2:ℕ):ℝ)*x →
  ∀ D ⊆ H, (∀ A ⊆ H, Witness A q b n → ∃ E ∈ A, E ∈ D ∨ E ∈ C) → Heavy q (x/2) D

theorem Resistant.heavy (h : Resistant H q b n x) (hx : 0 ≤ x) : Heavy q (x/2) H := by
  refine h ∅ (by simp) (by rw [bill_none];positivity) H Subset.rfl ?_
  intro A hs ha
  obtain ⟨E,he⟩ := ha.1
  exact ⟨E,he,.inl (hs he)⟩

theorem place_all [Fintype V] [Fintype U] [Nonempty U] {K : Graph U}
    (hh : Witness H q b n) (hq : 0 < q) (hu : q ≤ 1) (hb : 0 ≤ b)
    (hk : rich K (Fintype.card V) ((2*n^2+1)*l) univ) (hl : 0 < l) (he : q ≤ l*q^Fintype.card V) :
    ∃ B : Graph U, Twin B ∧ Resistant B q b n (q*Fintype.card U) ∧
      HalfWitness B univ q b n ∧ (∀ E ∈ B, E.card ≤ Fintype.card V) := by
  choose! J hj hs using fun G h => hh.place hq hb G (hk.1.2 G h).2
  refine ⟨K.biUnion J,merge (fun i hi => (hj i hi).2.1) ?_,?_,?_,?_⟩
  · intro E he F hf hn P hp Q hq
    exact (card_le_card (inter_subset_inter (hs E he P hp) (hs F hf Q hq))).trans
      (hk.1.1 E he F hf hn)
  · intro X hx hx' D _ hd C hc
    have hk' := after_discard hk hq hu he hx (by rw [card_univ,mul_assoc];exact hx')
    have h (G) (hG' : G ∈ avoid K X) : ∃ E ∈ C, E ⊆ G := by
      obtain ⟨hG,hX⟩ := mem_avoid hG'
      obtain ⟨E,hm,hE⟩ := hd (J G) (fun _ h => mem_biUnion.mpr ⟨G,hG,h⟩) (hj G hG)
      obtain ⟨P,hp,hP⟩ := hc.1 E (hE.resolve_right (fun h => hX E h (hs G hG _ hm)))
      exact ⟨P,hp,hP.trans (hs G hG _ hm)⟩
    have := Traces.Rows.linear_floor hk' (fun E h => (hc.2 E h).1) h hq hu he
    linarith
  · intro S hS h
    have hp : 0 < (induced K S).card :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hl) (card_pos.mpr univ_nonempty)) (hk.2 S hS h)
    obtain ⟨G,hG⟩ := card_pos.mp hp
    obtain ⟨hg,hs'⟩ := mem_filter.mp hG
    refine ⟨J G,?_,hj G hg⟩
    exact fun E hm => mem_filter.mpr ⟨mem_biUnion.mpr ⟨G,hg,hm⟩,(hs G hg _ hm).trans hs'⟩
  · intro E he
    obtain ⟨F,hf,hE⟩ := mem_biUnion.mp he
    exact (card_le_card (hs F hf E hE)).trans_eq (hk.1.2 _ hf).2

end
end Flagship.Containers.Routing.Soft.Families
