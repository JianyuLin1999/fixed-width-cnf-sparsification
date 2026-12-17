import MaxDegreePrice

/-!
# A common split for total clause mass and peak occurrence
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem zero_off (F : CNF n) (S : Set (Assignment n)) {l : Fin n × Bool}
    (hl : l.1 ∉ moving S) : degree (pairs F S) l = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun _ h =>
    hl (pair_live (hits_iff.mp h).1 (hits_iff.mp h).2)

theorem pivot (ht : History F S t) (hn : 0 < n) (hD : 0 < D) (hu : 0 ≤ x)
    (h : ¬ Stop F S D x) (hh : ¬Heavy F S x) :
    ∃ i ∈ moving S, ∃ b, (∀ l, degree (pairs F S) l ≤ degree (pairs F S) (i,b)) ∧
    (t:ℝ) ≤ n/(8*D) := by
  obtain ⟨⟨i,b⟩,_,hl⟩ := exists_max_image univ (degree (pairs F S))
    (show (univ : Finset (Fin n × Bool)).Nonempty from ⟨(⟨0,hn⟩,true),mem_univ _⟩)
  have hm : ∀ l, degree (pairs F S) l ≤ degree (pairs F S) (i,b) := fun l => hl l (mem_univ l)
  have hp : 8*D ≤ (degree (pairs F S) (i,b) : ℝ) ∨
      2*n*D ≤ ((moving S).card:ℝ) * degree (pairs F S) (i,b) := by
    by_cases hs : 8*D ≤ (degree (pairs F S) (i,b) : ℝ)
    · exact .inl hs
    have hc : ¬((pairs F S).card : ℝ) ≤ n * (D+x) := by
      intro he
      exact h ⟨he,fun l => le_trans (Nat.cast_le.mpr (hm l)) (not_le.mp hs).le⟩
    have ha : ((moving S).card:ℝ) ≤ n := by
      exact_mod_cast ((card_le_univ (moving S)).trans_eq (Fintype.card_fin n))
    right
    nlinarith only [not_le.mp hc, degree_total hh hm, mul_le_mul_of_nonneg_right ha hu,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu]
  refine ⟨i,?_,b,hm,number_limit hD (ht (i,b)) hn hp⟩
  by_contra hi
  rw [zero_off F S (l := (i,b)) hi,Nat.cast_zero,mul_zero] at hp
  rcases hp with ha|ha <;> exact (not_le.mpr (by positivity)) ha

end
end Flagship.Binary
