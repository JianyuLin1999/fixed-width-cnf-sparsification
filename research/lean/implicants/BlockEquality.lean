import BlockIndependent
import BlockInject

/-!
# Equality for the uniform weight of prime implicants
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

theorem independent_weight (hc : ∀ E ∈ L, coherent E) (hw : ∀ E ∈ L, E ⊆ literals W)
    (hm : matching k L) :
    (1-(1/2:ℝ)^k)^L.card ≤ primeWeight k L W := by
  induction L using Finset.induction_on with
  | empty =>
    have hh : ∅ ∈ primes (∅ : Graph (Lit V)) W := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),(prime_iff hc).mpr ?_⟩
      simp [coherent,minimal,meets]
    have h := single_le_sum (f:=fun R => scalar k ^ R.card) (fun _ _ =>
      pow_nonneg (nn k) _) hh
    simpa only [primeWeight,card_empty,pow_zero] using h
  | @insert E L he ih =>
    have h : E ∈ insert E L := mem_insert_self ..
    have ha : ∀ F ∈ L, apartVars E F :=
      fun F hf => hm.2 E h F (mem_insert_of_mem hf) (by rintro rfl;exact he hf)
    have hs : matching k L := ⟨fun F hf => hm.1 F (mem_insert_of_mem hf),
      fun F hf R hr => hm.2 F (mem_insert_of_mem hf) R (mem_insert_of_mem hr)⟩
    have ht := fun F (hf : F ∈ L) => hc F (mem_insert_of_mem hf)
    have hu := fun F (hf : F ∈ L) => hw F (mem_insert_of_mem hf)
    rw [card_insert_of_notMem he,pow_succ',←by_size]
    apply le_trans _ (choices ht (hc E h) ha (hw E h) (hm.1 _ h))
    rw [by_size]
    exact mul_le_mul_of_nonneg_left (ih ht hu hs)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

theorem sufficient (hc : ∀ E ∈ L, coherent E) (hw : ∀ E ∈ L, E ⊆ literals W)
    (hm : matching k L) :
    primeWeight k L W = (countSat L W:ℝ)/2^W.card := by
  refine le_antisymm (fair hc (fun E he => (hm.1 E he).le) W) ?_
  rw [←proportion,independent_probability hc hw hm]
  exact independent_weight hc hw hm

theorem equality (hk : 0 < k) (hr : ∀ E ∈ L, E.card ≤ k) (hc : ∀ E ∈ L, coherent E)
    (hw : ∀ E ∈ L, E ⊆ literals W) :
    primeWeight k L W = (countSat L W:ℝ)/2^W.card ↔ countSat L W = 0 ∨ matching k L := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr (necessary hk hr hc hw h)
  rintro (h|h)
  · refine le_antisymm (fair hc hr W) ?_
    simpa only [h,Nat.cast_zero,zero_div] using
      (show (0:ℝ)/2^W.card ≤ primeWeight k L W by rw [zero_div];exact weight_nn ..)
  exact sufficient hc hw h

end Stability

end
end Flagship.Containers.Routing.Transversal
