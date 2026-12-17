import PacketAccess
import PacketDeterministic

/-!
# Tests for the printed formula and the cost of marking absent pairs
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

variable {v y : Fin h} {i : Fin L} {j : ZMod p} {x : Point p K}
  {f : Fin M → Vec p d}

omit [Fact p.Prime] in
theorem clause_test {Y : Alphabet h M} (l : Fin m) :
    clause l v y ∈ input m Y ↔ separated Y v y := by
  refine ⟨?_,fun h => input_iff.mpr ⟨l,v,y,h,rfl⟩⟩
  intro h
  obtain ⟨c,s,t,hh,he⟩ := input_iff.mp h
  have hx : v ≠ y := by
    intro e
    have hw := clause_size c hh.1
    rw [← he,e] at hw
    simp [clause] at hw
  have hm (x) (hm : pos l x ∈ clause l v y) : x = s ∨ x = t := by
    rw [he] at hm
    simp only [clause,mem_insert,mem_singleton,pos,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at hm
    tauto
  rcases hm v (mem_insert_self ..) with rfl|rfl <;>
    rcases hm y (mem_insert_of_mem (mem_singleton_self _)) with rfl|rfl
  · exact (hx rfl).elim
  · exact hh
  · exact ⟨hx,fun b hv hy => hh.2 b hy hv⟩
  exact (hx rfl).elim

theorem local_access {g : Fin (p^degreeCount K) → Vec p (degreeCount K)}
    (hg : Injective g) (l : Fin m) :
    clause l v y ∈ input m (explicitAlphabet t γ e g) ↔
      v ≠ y ∧ ¬ ∃ j ∈ directions p (widthCount K t), ∃ k ∈ directions p (widthCount K t),
        ∃ i l : Fin (rows p K), ∃ c : Vec p (degreeCount K),
        equations γ (e v) j i c ∧ equations γ (e y) k l c := by
  have hs := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg,by rw [Fintype.card_fin,vec_card]⟩).2
  rw [clause_test]
  exact separated_test hs

theorem Base.marking (ha : Base Z D e t u a) (hk : 4 ≤ K) (hm : M = p^degreeCount K) :
    ∑ b, (letters D Z e b).card^2 ≤ D.card^2 * p^(2*K) := by
  refine (sum_le_card_nsmul _ _ ((p*(D.card*p))^2) (fun b _ =>
    Nat.pow_le_pow_left (ha.letter_size b) _)).trans_eq ?_
  rw [smul_eq_mul,card_univ,Fintype.card_fin,hm,
    show 2*K = degreeCount K + 4 by unfold degreeCount; omega,pow_add]
  ring


end
end Flagship.Folded
