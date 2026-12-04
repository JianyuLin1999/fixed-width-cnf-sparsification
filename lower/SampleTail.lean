import Mathlib.Tactic

/-! Exact counting for independent uniform draws, without assuming a
probability distribution in the statement. All tail bounds are integer
inequalities. Collision events use the same tail bound on singletons. -/
namespace Phase9.SampleTail
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
def hits {M : ℕ} (D : Finset Ω) (x : Fin M → Ω) := univ.filter (fun i => x i∈D)
noncomputable def pat {M : ℕ} (D : Finset Ω) (A : Finset (Fin M)) :=
  univ.filter fun x : Fin M → Ω => A⊆hits D x
noncomputable def tail (M q : ℕ) (D : Finset Ω) :=
  univ.filter fun x : Fin M → Ω => q≤(hits D x).card

theorem cylinder {M : ℕ} (D : Finset Ω) (A : Finset (Fin M)) :
    (pat D A).card = D.card^A.card * (Fintype.card Ω)^(M-A.card) := by
  classical
  let f (i : Fin M) (a : Ω) : ℕ := if i∈A then (if a∈D then 1 else 0) else 1
  have prod (x : Fin M → Ω) : (∏ i,f i (x i)) = if A⊆hits D x then 1 else 0 := by
    by_cases ok : A⊆hits D x
    · rw [if_pos ok]
      apply prod_eq_one; intro i _
      by_cases hi : i∈A
      · have := (mem_filter.mp (ok hi)).2
        simp [f,hi,this]
      · simp [f,hi]
    · obtain ⟨i,hi,hb⟩ := not_subset.mp ok
      have bad : x i∉D := by simpa [hits] using hb
      rw [if_neg ok]; apply prod_eq_zero (mem_univ i); simp [f,hi,bad]
  have count (i : Fin M) : (∑ a,f i a) = if i∈A then D.card else Fintype.card Ω := by
    by_cases hi : i∈A <;> simp [f,hi]
  calc
    _ = ∑ x : Fin M → Ω, ∏ i,f i (x i) := by simp_rw [prod]; simp [pat,sum_boole]
    _ = ∏ i : Fin M, ∑ a,f i a := (Fintype.prod_sum ..).symm
    _ = _ := by simp_rw [count]; rw [prod_ite]; have co : (univ.filter (fun i : Fin M => i∉A))=Aᶜ := by ext; simp
                simp [co,card_compl]

theorem bound (M q : ℕ) (D : Finset Ω) :
    (tail M q D).card ≤ M.choose q * D.card^q * (Fintype.card Ω)^(M-q) := by
  classical
  let choices := (univ : Finset (Fin M)).powersetCard q
  have sub : tail M q D ⊆ choices.biUnion (pat D) := by
    intro x h
    obtain ⟨A,ha,hq⟩ := exists_subset_card_eq (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hq⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  calc
    _ ≤ _ := (card_le_card sub).trans (card_biUnion_le ..)
    _ = ∑ _A∈choices,(D.card^q*(Fintype.card Ω)^(M-q)) := by
      apply sum_congr rfl; intro A ha; rw [cylinder,(mem_powersetCard.mp ha).2]
    _ = _ := by simp [choices,card_powersetCard,Nat.mul_assoc]

/-- Simultaneous avoidance of all overrepresented tests, optionally together
with repeated samples. The right hand side in the premise counts all tuples. -/
theorem distinct_sample {J : Type*} [Fintype J] (M q : ℕ) (D : J → Finset Ω)
    (room : (∑ j, M.choose q * (D j).card^q * (Fintype.card Ω)^(M-q)) +
      (Fintype.card Ω)*(M.choose 2*(Fintype.card Ω)^(M-2)) < (Fintype.card Ω)^M) :
    ∃ x : Fin M → Ω, Function.Injective x ∧ ∀ j,(hits (D j) x).card < q := by
  classical
  let bad := univ.biUnion fun j => tail M q (D j)
  let dup := univ.biUnion fun a : Ω => tail M 2 {a}
  have b : bad.card ≤ ∑ j,M.choose q*(D j).card^q*(Fintype.card Ω)^(M-q) :=
    (card_biUnion_le ..).trans (sum_le_sum fun j _ => bound M q (D j))
  have d : dup.card ≤ (Fintype.card Ω)*(M.choose 2*(Fintype.card Ω)^(M-2)) := by
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑ _a : Ω,M.choose 2*(Fintype.card Ω)^(M-2) := by
        apply sum_le_sum; intro a _; simpa using bound M 2 ({a}:Finset Ω)
      _ = _ := by simp
  have small : (bad∪dup).card < (univ : Finset (Fin M → Ω)).card := by
    simpa [Fintype.card_fun] using ((card_union_le bad dup).trans (Nat.add_le_add b d)).trans_lt room
  obtain ⟨x,_,avoid⟩ := exists_mem_notMem_of_card_lt_card small
  have no := not_or.mp (mt mem_union.mpr avoid)
  refine ⟨x,?_,?_⟩
  · intro i j eq
    by_contra ne
    have sub : {i,j} ⊆ hits {x i} x := by
      intro a ha; rcases (show a=i ∨ a=j by simpa using ha) with rfl|rfl <;> simp [hits,eq]
    have large : 2≤(hits {x i} x).card := by simpa [ne] using card_le_card sub
    exact no.2 (mem_biUnion.mpr ⟨x i,mem_univ _,mem_filter.mpr ⟨mem_univ _,large⟩⟩)
  · intro j
    by_contra! h
    exact no.1 (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
end Phase9.SampleTail
