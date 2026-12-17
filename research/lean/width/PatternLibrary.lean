import SharedGate

/-!
# A downward-closed library of shared conjunctions

The empty pattern is included, when present, as one bit forced true.
All other patterns use the same two- or three-clause recurrence.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} {k : ℕ}

structure Library (X : Type) where
  words : Finset (Clause X)
  closed : ∀ S ∈ words, ∀ T ⊆ S, T ∈ words

namespace Library
variable (G : Library X)

abbrev Key := ↥G.words
abbrev Realized := X ⊕ G.Key

def remove (S : G.Key) (l : Lit X) : G.Key :=
  ⟨S.val.erase l,G.closed S.val S.property _ (erase_subset _ _)⟩

def equations (k : ℕ) (S : G.Key) : CNF G.Realized :=
  if h : S.val.Nonempty then
    gate k h.choose S (G.remove S h.choose)
  else {{pos S}}

def setup (k : ℕ) : CNF G.Realized := univ.biUnion (G.equations k)

theorem count (k : ℕ) : (G.setup k).card ≤ 3*G.words.card := by
  have h (S : G.Key) (_ : S ∈ univ) : (G.equations k S).card ≤ 3 := by
    unfold equations
    split
    · exact gate_count _ _ _ _
    simp
  apply (card_biUnion_le_card_mul _ _ _ h).trans
  simp [Key,Nat.mul_comm]

theorem width (hk : 2 ≤ k) : Width (G.setup k) k := by
  intro C hc
  obtain ⟨S,_,hs⟩ := mem_biUnion.mp hc
  unfold equations at hs
  split at hs
  · exact gate_width hk _ _ _ C hs
  rw [mem_singleton.mp hs,card_singleton]
  omega

def eval (x : Assignment X) (S : G.Key) : Bool :=
  decide (∀ l ∈ S.val, x l.1 = l.2)

@[simp] theorem eval_true (x : Assignment X) (S : G.Key) :
    G.eval x S = true ↔ ∀ l ∈ S.val, x l.1 = l.2 := by simp [eval]

theorem step (x : Assignment X) (S : G.Key) {l : Lit X} (hl : l ∈ S.val) :
    G.eval x S = true ↔ x l.1 = l.2 ∧ G.eval x (G.remove S l) = true := by
  rw [eval_true,eval_true]
  constructor
  · exact fun h => ⟨h l hl,fun i hi => h i (mem_of_mem_erase hi)⟩
  rintro ⟨hh,hs⟩ i hi
  by_cases he : i = l
  · rwa [he]
  exact hs i (mem_erase.mpr ⟨he,hi⟩)

theorem works (k : ℕ) (x : Assignment X) :
    Sat (G.setup k) (Sum.elim x (G.eval x)) := by
  rw [setup,sat_multi]
  intro S _
  by_cases h : S.val.Nonempty
  · rw [equations,dif_pos h,gate_spec]
    exact ⟨(G.step x S h.choose_spec).mp,
      fun _ hl ht => (G.step x S h.choose_spec).mpr ⟨hl,ht⟩⟩
  have he : G.eval x S = true := (G.eval_true _ _).mpr (by rw [not_nonempty_iff_eq_empty.mp h]; simp)
  rw [equations,dif_neg h]
  intro C hc
  rw [mem_singleton.mp hc]
  exact ⟨pos S,mem_singleton_self _,he⟩

theorem reflects {x : Assignment X} {y : Assignment G.Key}
    (hy : Sat (G.setup k) (Sum.elim x y)) (S : G.Key) :
    (y S = true → G.eval x S = true) ∧ (3 ≤ k → G.eval x S = true → y S = true) := by
  have ha := sat_multi.mp hy
  suffices ∀ n, ∀ T : G.Key, T.val.card ≤ n →
      (y T = true → G.eval x T = true) ∧ (3 ≤ k → G.eval x T = true → y T = true) from
    this S.val.card S le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T ht
    have hT := ha T (mem_univ _)
    by_cases h : T.val.Nonempty
    · rw [equations,dif_pos h,gate_spec] at hT
      rw [G.step x T h.choose_spec]
      let U := G.remove T h.choose
      have hu : U.val.card < n := (card_erase_lt_of_mem h.choose_spec).trans_le ht
      obtain ⟨hf,hb⟩ := ih _ hu U le_rfl
      exact ⟨fun hi => ⟨(hT.1 hi).1,hf (hT.1 hi).2⟩,
        fun hk hi => hT.2 hk hi.1 (hb hk hi.2)⟩
    rw [equations,dif_neg h] at hT
    obtain ⟨l,hl,hh⟩ := hT _ (mem_singleton_self _)
    rw [mem_singleton.mp hl] at hh
    exact ⟨fun _ => (G.eval_true _ _).mpr (by rw [not_nonempty_iff_eq_empty.mp h]; simp),
      fun _ _ => hh⟩

theorem determined (hk : 3 ≤ k) {x : Assignment X} {y : Assignment G.Key}
    (hy : Sat (G.setup k) (Sum.elim x y)) : y = G.eval x := by
  funext S
  obtain ⟨h₁,h₂⟩ := G.reflects hy S
  exact Bool.eq_iff_iff.mpr ⟨h₁,h₂ hk⟩

end Library
end
end Flagship.Grouping
