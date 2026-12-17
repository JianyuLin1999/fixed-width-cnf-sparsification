import ProductEvents

/-!
# The exponential insertion test in product and conditional form
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}


variable [Fintype V] [DecidableEq V] {G : Graph V}

def Tested (G : Graph V) (p a : ℝ) :=
  ∀ A, Legal G A → a^A.card ≤ 1 - deficit G (mu p G) A

def chance (p : ℝ) (G : Graph V) (A : Finset V) :=
  prodAvg p univ (fun Y => mark (Legal G (Y ∪ A)))

omit [DecidableEq V] in
theorem loss_factor (hp : p < 1/2) (G : Graph V) (f : Finset V → ℝ) :
    prodAvg p univ (fun Y => mark (Legal G Y)*f Y) =
      (1-p)^Fintype.card V * (∑ Y, bWeight p G Y * f Y) := by
  have ht : 0 < 1-p := by linarith
  rw [prodAvg,powerset_univ,card_univ,mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : Legal G Y
  · rw [mark_true h,one_mul,bWeight,if_pos h,div_pow]
    have he : (1-p)^Fintype.card V = (1-p)^(Fintype.card V-Y.card) * (1-p)^Y.card := by
      rw [← pow_add,Nat.sub_add_cancel (card_le_univ _)]
    rw [he]
    field_simp
  simp [h,bWeight]

theorem normalizer (hp : p < 1/2) (G : Graph V) :
    chance p G ∅ = (1-p)^Fintype.card V * Z p G := by
  simpa [chance,Z] using loss_factor hp G (fun _ => 1)

theorem conditional (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G) (A : Finset V) :
    chance p G A = chance p G ∅ * (1-deficit G (mu p G) A) := by
  have ht := normalizer hp' (G.image fun E => E \ A)
  rw [Z_shift hp hp' he] at ht
  rw [normalizer hp',mul_assoc,← ht]
  simp [chance,legal_shift]

theorem mass_pos (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G) :
    0 < chance p G ∅ := by
  rw [normalizer hp']
  exact mul_pos (pow_pos (by linarith) _) (zero_lt_one.trans_le (Z_one_le hp hp' he))

theorem tested_iff (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G) :
    Tested G p a ↔ ∀ A, Legal G A → a^A.card * chance p G ∅ ≤ chance p G A := by
  apply forall_congr'
  intro A
  apply imp_congr_right
  intro _
  rw [conditional hp hp' he A,mul_comm (chance p G ∅),mul_le_mul_iff_of_pos_right (mass_pos hp hp' he)]

end
end Flagship.Containers.Test
