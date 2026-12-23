import BlockFreeBits

/-!
# The success probability for clauses on disjoint variables
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability
variable {L K : Graph (Lit V)} {P₀ Q₀ E₀ F₀ R₀ : Finset (Lit V)} {l₀ : Lit V}

theorem fail (L : Graph (Lit V)) (E : Finset (Lit V)) (Y : Finset V) :
    Satisfies (insert E L) (assign Y) ↔ Satisfies L (assign Y) ∧ ¬silent E Y := by
  constructor
  · intro h
    obtain ⟨l,hl,ht⟩ := h E (mem_insert_self ..)
    exact ⟨fun F hf => h F (mem_insert_of_mem hf),fun hh => hh l hl ht⟩
  rintro ⟨h,ht⟩ F hf
  rcases mem_insert.mp hf with rfl|he
  · unfold silent at ht
    push Not at ht
    exact ht
  exact h _ he

theorem new_probability (hc : coherent E₀) (hw : E₀ ⊆ literals W)
    (ha : ∀ F ∈ L, apartVars E₀ F) :
    probSat (insert E₀ L) W (fun _ => 1/2) =
      (1-(1/2:ℝ)^E₀.card) * probSat L W (fun _ => 1/2) := by
  rw [sub_mul,one_mul,←fresh_probability hc hw ha,eq_sub_iff_add_eq]
  rw [probSat,probSat,←Rounding.both]
  refine congrArg (mean W _) ?_
  funext Y
  by_cases h₁ : Satisfies L (assign Y) <;> by_cases h₂ : silent E₀ Y <;>
    simp [dark,fail,h₁,h₂]

theorem independent_probability (hc : ∀ E ∈ L, coherent E) (hw : ∀ E ∈ L, E ⊆ literals W)
    (hm : matching k L) :
    probSat L W (fun _ => 1/2) = (1-(1/2:ℝ)^k)^L.card := by
  induction L using Finset.induction_on with
  | empty =>
    have hh : (fun Y => if Satisfies (∅ : Graph (Lit V)) (assign Y) then (1:ℝ) else 0) =
        (fun _ => 1) := by funext; simp [Satisfies]
    simp [probSat,hh,mean_const]
  | @insert E L he ih =>
    have h : E ∈ insert E L := mem_insert_self ..
    have ha : ∀ F ∈ L, apartVars E F :=
      fun F hf => hm.2 E h F (mem_insert_of_mem hf) (by rintro rfl;exact he hf)
    have hs : matching k L := ⟨fun F hf => hm.1 F (mem_insert_of_mem hf),
      fun F hf R hr => hm.2 F (mem_insert_of_mem hf) R (mem_insert_of_mem hr)⟩
    rw [new_probability (hc E h) (hw E h) ha,hm.1 E h,
      ih (fun F hf => hc F (mem_insert_of_mem hf)) (fun F hf => hw F (mem_insert_of_mem hf)) hs,
      card_insert_of_notMem he,pow_succ,mul_comm]

end Stability

end
end Flagship.Containers.Routing.Transversal
