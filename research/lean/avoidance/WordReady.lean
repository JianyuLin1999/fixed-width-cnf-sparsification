import WordShort

/-!
# Finite conditions for replacing a hypergraph by its rare short sets
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def reduced (ι J : Type) [Fintype ι] [Fintype J] (t c : ℝ) :=
  rare (test ι J) univ ∅ t c (Fintype.card J)

structure Ready (ι J : Type) [Fintype ι] [Fintype J] (t : ℝ) : Prop where
  hm : 2 ≤ Fintype.card ι
  hn : Fintype.card (ι × J) ≤ Fintype.card (ι → J)
  ht : 0 ≤ t
  pair : Fintype.card (ι × J) * Real.exp (size ι J * (-t/2)) ≤ 1/2
  few : law (univ : Finset (ι → J)) t (thin (Fintype.card (ι × J))) ≤ Real.exp (size ι J * -t)

theorem in_reduced {A : Finset (ι → J)} :
    A ∈ reduced ι J t c ↔ A.Nonempty ∧ A.card ≤ Fintype.card J ∧
      (∃ E ∈ test ι J, A ⊆ E) ∧ Z (test ι J) univ t A < c^A.card * Z (test ι J) univ t ∅ := by
  simp only [reduced,rare,mem_filter,mem_powerset,subset_univ,true_and,empty_union]

theorem good : Based (reduced ι J t c) univ :=
  fun _ h => ⟨(in_reduced.mp h).1,subset_univ _⟩

variable [Nontrivial J]

theorem full_count (h : Ready ι J t) :
    Fintype.card J < Fintype.card (ι × J) := by
  have := Nat.mul_le_mul_right (Fintype.card J) h.hm
  have := Fintype.one_lt_card (α:=J)
  rw [Fintype.card_prod]
  omega

theorem original_legal (h : Ready ι J t) {A : Finset (ι → J)} (ha : A ∈ reduced ι J t c) :
    Legal (test ι J) A := of_small (lt_of_le_of_lt (in_reduced.mp ha).2.1 (full_count h))

variable [AddGroup J]

theorem reduced_uniform (h : Ready ι J t) (hc : 0 ≤ c) (hs : c ≤ 1/8)
    {A : Finset (ι → J)} (ha : A ∈ reduced ι J t c) : A.card = Fintype.card J := by
  obtain ⟨hn,hd,_,he⟩ := in_reduced.mp ha
  by_contra! hh
  have hk := short_ratio hc hs A hn (lt_of_le_of_ne hd hh)
  let b := Real.exp (size ι J * -t)
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hu := Z_upper h.ht (∅ : Finset (ι → J))
  rw [holes_empty,card_univ] at hu
  have hu' : Z (test ι J) univ t ∅ ≤ 2*Fintype.card (ι × J)*b := by
    have hr : 1 ≤ (Fintype.card (ι × J):ℝ) := by
      exact_mod_cast show 1 ≤ Fintype.card (ι × J) from Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) (full_count h))
    change _ ≤ _*b+_ at hu
    have hf := h.few
    change _ ≤ b at hf
    linarith [mul_le_mul_of_nonneg_right hr hb]
  apply he.not_ge
  apply (mul_le_mul_of_nonneg_left hu' (pow_nonneg hc A.card)).trans
  apply le_trans _ (Z_lower h.ht h.pair A)
  change _ ≤ _*(b/2)
  linarith [mul_le_mul_of_nonneg_right hk hb]

end
end Flagship.Containers.Routing.Sprinkle.Words
