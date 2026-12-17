import RatioSquare
import UniversalFamily

/-!
# Simultaneous embedding after the first round
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

variable {ι : Type*} {L : Finset ι} {A : ι → Graph V}

theorem after_first (hj : 4 ≤ j) (hn : W.card ≤ 2^j)
    (hr : ∀ i ∈ L, ∀ E ∈ A i, E ⊆ W)
    (hq : 0 < q) (hp : 4096 * (j:ℝ)^2 * q ≤ p) (hp' : p ≤ 1)
    (X : Finset V) (y : ℝ) :
    coin W p (fun Y => misses L A (X ∪ Y)) ≤
      defect L A q y X + L.card * Real.exp (-(p*y/(4*q))) := by
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  by_cases h : ready L A q y X
  · rw [defect,if_pos h,zero_add]
    refine (coin_mono hp₀ hp' fun Y _ => miss_bound L A X Y).trans ?_
    rw [coin_sum L W p (fun i Y => okay (rest (A i) X) Y)]
    refine (sum_le_sum (g := fun _ => Real.exp (-(p*y/(4*q)))) ?_).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
    intro i hi
    refine RatioBound.fourth (by omega) hn ?_ hq hp hp' (h i hi)
    intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    exact sdiff_subset.trans (hr i hi E he)
  rw [defect,if_neg h]
  refine le_trans (b := coin W p (fun _ => 1)) (coin_mono hp₀ hp' ?_) ?_
  · intro Y _
    unfold misses; split <;> norm_num
  rw [coin_fixed]
  exact le_add_of_nonneg_right (by positivity)

theorem two_round (hj : 4 ≤ j) (hn : W.card ≤ 2^j)
    (hr : ∀ i ∈ L, ∀ E ∈ A i, E ⊆ W)
    (hq : 0 < q) (hp : 4096 * (j:ℝ)^2 * q ≤ p)
    (hp' : 2*p ≤ u) (hu : u ≤ 1) (y : ℝ) :
    coin W u (misses L A) ≤ coin W p (defect L A q y) +
      L.card * Real.exp (-(p*y/(4*q))) := by
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  have h₁ : p ≤ 1 := by linarith
  have hx : 0 ≤ 2*p-p^2 := by nlinarith
  have he : 2*p-p^2 ≤ u := by nlinarith [sq_nonneg p]
  refine (coin_decreasing hx he hu (misses_anti L A) W).trans ?_
  rw [←coin_twice]
  refine (coin_mono hp₀ h₁ (fun X _ => after_first hj hn hr hq hp h₁ X y)).trans_eq ?_
  rw [coin_plus,coin_fixed]

end Sprinkle

end
end Flagship.Containers.Routing
