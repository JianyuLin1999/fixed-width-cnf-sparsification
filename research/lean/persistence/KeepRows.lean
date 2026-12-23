import KeepCompletion

/-!
# Summing over the blocked points only
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem support_eq (H : Graph V) (W Y : Finset V) (w : V → ℝ) (b : Finset V → ℝ) :
    (∑ R ∈ W.powerset, if Legal H Y ∧ fan H W Y R
       then b R * charge w (pivots H Y R) else 0) =
    okay H Y * (∑ R ∈ (blocked H W Y).powerset, b R *
      (if 2 ≤ R.card then charge w (pivots H Y R) else 0)) := by
  have he : W.powerset.filter (fun R => R ⊆ blocked H W Y) = (blocked H W Y).powerset := by
    ext R
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans (filter_subset ..)
  rw [←he,sum_filter]
  by_cases hy : Legal H Y
  · simp only [okay,hy,↓reduceIte,one_mul,true_and,fan]
    refine sum_congr rfl fun R _ => ?_
    by_cases ht : R ⊆ blocked H W Y <;> simp [ht,mul_ite]
  simp [hy,okay]

theorem second (H : Graph V) (W : Finset V) (z q w : V → ℝ) :
    layer H W z q w 2 = volume W z fun Y =>
      okay H Y * ∑ P ∈ (blocked H W Y).powersetCard 2, product q P * charge w (pivots H Y P) := by
  unfold layer transform volume
  simp only [support_eq,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun Y _ => ?_
  apply congrArg (product z Y * ·)
  apply congrArg (okay H Y * ·)
  refine sum_congr rfl fun P _ => ?_
  by_cases hh : P.card = 2 <;> simp [hh]

end
end Flagship.Containers.Routing.Persistence
