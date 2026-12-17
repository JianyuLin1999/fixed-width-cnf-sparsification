import PacketCounts

/-!
# A finite coarse partition of sets with bounded total mass
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {X V : Type*} {R : ℕ} {S : Finset X} {Y : X → Finset V}

theorem pack_light (hr : 0 < R) (hs : ∑ x ∈ S, (Y x).card ≤ n)
    (hl : ∀ x ∈ S, R*(Y x).card ≤ n) :
    ∃ B : Fin R → Finset V, (∑ i, (B i).card) ≤ ∑ x ∈ S, (Y x).card ∧
      (∀ i, R*(B i).card ≤ 2*n) ∧ ∀ x ∈ S, ∃ i, Y x ⊆ B i := by
  let _ : NeZero R := ⟨hr.ne'⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert x S hx ih =>
    rw [sum_insert hx] at hs ⊢
    obtain ⟨B,hb,hc,hd⟩ := ih (by omega) (fun _ hy => hl _ (mem_insert_of_mem hy))
    have hsum : ∑ i, R*(B i).card ≤ ∑ _ : Fin R, n := by
      rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hsum
    let C := fun j => if j = i then Y x ∪ B j else B j
    refine ⟨C,?_,?_,?_⟩
    · have hn : ∑ j, (C j).card ≤ ∑ j, ((if j = i then (Y x).card else 0) + (B j).card) := by
        refine sum_le_sum (fun j _ => ?_)
        by_cases e : j = i
        · simpa [C,e] using card_union_le (Y x) (B i)
        simp [C,e]
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hn
      exact hn.trans (Nat.add_le_add_left hb _)
    · intro j
      by_cases e : j = i
      · subst j
        rw [show C i = Y x ∪ B i by simp [C]]
        have hb' := Nat.mul_le_mul_left R (card_union_le (Y x) (B i))
        rw [Nat.mul_add] at hb'
        have hx' := hl x (mem_insert_self ..)
        omega
      simpa [C,e] using hc j
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact ⟨i, by simp [C]⟩
    obtain ⟨j,hj⟩ := hd y h
    exact ⟨j,hj.trans (by unfold C; split <;> simp)⟩


end
end Flagship.Folded
