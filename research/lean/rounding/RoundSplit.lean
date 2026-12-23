import RoundTrace

/-!
# A lower bound at every partition
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem single_split (hb : 0 ≤ b S) (T : Finset V) (f : V → V) :
    (if (S ∩ T).Nonempty then b S else 0) ≤
    (if splitAt T f S then b S else 0) +
    ∑ i ∈ T.image f, if (S ∩ T).Nonempty ∧ S ∩ T ⊆ fibre T f i then b S else 0 := by
  have h : 0 ≤ ∑ i ∈ T.image f, if (S ∩ T).Nonempty ∧ S ∩ T ⊆ fibre T f i
      then b S else 0 := sum_nonneg fun _ _ => by split <;> positivity
  by_cases hp : splitAt T f S
  · rw [if_pos hp]
    split <;> linarith
  rw [if_neg hp,zero_add]
  split
  · rename_i hn
    obtain ⟨v,hv⟩ := hn
    have hs : S ∩ T ⊆ fibre T f (f v) := by
      intro u hu
      exact mem_filter.mpr ⟨(mem_inter.mp hu).2, Classical.byContradiction fun h => hp ⟨u,hu,v,hv,h⟩⟩
    have hi := mem_image_of_mem f (mem_inter.mp hv).2
    exact le_trans (le_of_eq (if_pos (And.intro (show (S ∩ T).Nonempty from ⟨v,hv⟩)
      hs) (t:=b S) (e:=(0:ℝ))).symm)
      (single_le_sum (f:=fun i => if (S ∩ T).Nonempty ∧ S ∩ T ⊆ fibre T f i
        then b S else 0) (fun _ _ => by split <;> positivity) hi)
  · exact h

theorem Critical.split (ht : Critical A b T) (hb : ∀ S ∈ A, 0 ≤ b S)
    (hl : 2 ≤ (T.image f).card) :
    touch A b T ≤ crossing A b T f + T.card - (T.image f).card/2 ∧
    ((T.image f).card - 1:ℝ)/2 ≤ crossing A b T f := by
  have h : touch A b T ≤ crossing A b T f + ∑ i ∈ T.image f, traceMass A b T (fibre T f i) := by
    unfold touch crossing traceMass
    rw [sum_comm (s:=T.image f), ←sum_add_distrib]
    exact sum_le_sum fun S hS => single_split (hb S hS) T f
  have h₁ := sum_le_sum (s:=T.image f) (f:=fun i => traceMass A b T (fibre T f i))
    (g:=fun i => ((fibre T f i).card:ℝ) - 1/2)
    (fun i hi => ht.2.2 _ (piece_bounds hi hl).1 (piece_bounds hi hl).2)
  rw [sum_sub_distrib,pieces,sum_const,nsmul_eq_mul] at h₁
  constructor <;> linarith [ht.2.1]

end
end Flagship.Containers.Routing.Rounding
