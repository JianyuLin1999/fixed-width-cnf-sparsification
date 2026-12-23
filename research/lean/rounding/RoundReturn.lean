import RoundMerger
import RoundSplit

/-!
# The aggregate movement of a test family
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def totalChange (k n : ℕ) (A : Graph V) (b : Finset V → ℝ) (T : Finset V) (f : V → V) :=
  ∑ S ∈ A, b S * change k n T f S

theorem one_gain (hp : Pure T f) (n : ℕ) (hk : S.card ≤ k) :
    (if splitAt T f S then level k n ((T.image f).card-1) else 0)
      - (if (S ∩ T).Nonempty then (k:ℝ)^2 * score k n T f else 0) ≤ change k n T f S := by
  by_cases h : (S ∩ T).Nonempty
  · have hm := merge_reward hp k n S
    rw [←add_back] at hm
    rw [if_pos h]
    have hh : (S.card:ℝ) ≤ k := by exact_mod_cast hk
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
      (score_nn k n T f)
    linarith
  have hn : ¬splitAt T f S := fun ⟨v,hv,_⟩ => h ⟨v,hv⟩
  rw [if_neg hn,if_neg h,sub_zero]
  have ha (v : V) (hv : v ∈ S) : v ∉ T := fun h' => h ⟨v,mem_inter.mpr ⟨hv,h'⟩⟩
  exact sum_nonneg fun _ hu => sum_nonneg fun _ hv =>
    sub_nonneg.mpr (stay (ha _ hu) (ha _ hv) ..)

theorem gain (hp : Pure T f) (hb : ∀ S ∈ A, 0 ≤ b S)
    (hk : ∀ S ∈ A, S.card ≤ k) (n : ℕ) :
    crossing A b T f * level k n ((T.image f).card-1) -
    touch A b T * (k^2 * score k n T f) ≤ totalChange k n A b T f := by
  unfold crossing touch totalChange
  rw [sum_mul,sum_mul,←sum_sub_distrib]
  apply sum_le_sum
  intro S hs
  have h := mul_le_mul_of_nonneg_left (one_gain hp n (hk S hs)) (hb S hs)
  simpa only [mul_sub,mul_ite,ite_mul,mul_zero,zero_mul] using h

end
end Flagship.Containers.Routing.Rounding
