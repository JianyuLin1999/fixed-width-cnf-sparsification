import RatioScale

/-!
# Two-logarithm input for simultaneous avoidance on an arbitrary ground set
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem square_tail (hj : 1 ≤ j) (hn : W.card ≤ 2^j)
    (hr : ∀ E ∈ H, E ⊆ W)
    (hq : 0 < q) (hp : 4096*(j:ℝ)^2*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(3*q))) := by
  rw [pow_two,←mul_assoc] at hp
  exact logarithms hj hj hn (fun E he =>
    ⟨hr E he,(card_le_card (hr E he)).trans hn⟩) hq hp hu hw

theorem fourth (hj : 1 ≤ j) (hn : W.card ≤ 2^j)
    (hr : ∀ E ∈ H, E ⊆ W)
    (hq : 0 < q) (hp : 4096*(j:ℝ)^2*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hh : Heavy q (3*y/4) H := by
    intro G hg
    have hc : 0 ≤ bill q G := by
      rw [bill_sum];exact sum_nonneg fun E _ => pow_nonneg hq.le _
    linarith [hw G hg]
  apply (square_tail hj hn hr hq hp hu hh).trans_eq
  congr 2
  ring

/-- The input used at the three embedding steps in the earlier proof. -/
theorem compatible (hj : 4 ≤ j) (hn : W.card ≤ 2^j)
    (hr : ∀ E ∈ H, E ⊆ W)
    (hq : 0 < q) (hp : 16384*(j:ℝ)^3*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have ht : 4096*(j:ℝ)^2 ≤ 16384*(j:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hj' (sq_nonneg (j:ℝ))]
  exact fourth (by omega) hn hr hq ((mul_le_mul_of_nonneg_right ht hq.le).trans hp) hu hw

end
end Flagship.Containers.Routing.RatioBound
