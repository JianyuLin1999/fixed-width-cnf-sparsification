import RatioSquare
import PivotPrice

/-!
# Simultaneous success for all remainders of one size
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def Fills (G H : Host n) (d Δ : ℕ) (ρ : ℝ) (m : ℕ) : Prop :=
  ∀ J : Host m, J ⊆ pairs m → Deg J Δ → One J ρ →
    ∃ F ∈ admitted G d J, F ⊆ H

def lossAt (G : Host n) (d Δ : ℕ) (ρ : ℝ) (m : ℕ) (H : Host n) :=
  mark (¬Fills G H d Δ ρ m)

theorem loss_eq (G : Host n) (d Δ : ℕ) (ρ : ℝ) (m : ℕ) :
    lossAt G d Δ ρ m =
      misses (family m Δ (fun J => One J ρ)) (admitted G d) := by
  funext H
  unfold lossAt mark misses
  have h : ¬Fills G H d Δ ρ m ↔ ∃ J ∈ family m Δ (fun J => One J ρ),
      Legal (admitted G d J) H := by
    simp [Fills,Legal,family]
    aesop
  simp [h]

theorem simultaneous (hj : 4 ≤ j) (hn : (pairs n).card ≤ 2^j)
    (hq : 0 < q) (hp : 4096 * (j:ℝ)^2 * q ≤ p) (hp' : p ≤ 1)
    (h : ∀ J : Host m, J ⊆ pairs m → Deg J Δ → One J ρ →
      Heavy q m (admitted G d J)) :
    coin (pairs n) p (lossAt G d Δ ρ m) ≤
      (family m Δ (fun J => One J ρ)).card * Real.exp (-(p*m/(4*q))) := by
  let L := family m Δ (fun J => One J ρ)
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  rw [loss_eq]
  have h₁ (Y : Host n) : misses L (admitted G d) Y ≤ ∑ J ∈ L, okay (admitted G d J) Y := by
    simpa [rest] using miss_bound L (admitted G d) ∅ Y
  refine (coin_mono hp₀ hp' (fun Y _ => h₁ Y)).trans ?_
  rw [coin_sum L (pairs n) p (fun J Y => okay (admitted G d J) Y)]
  refine (sum_le_sum (g:=fun _ => Real.exp (-(p*m/(4*q)))) ?_).trans_eq
    (by simp [L])
  intro J hJ
  obtain ⟨hJ,hΔ,hρ⟩ := mem_filter.mp hJ
  exact RatioBound.fourth (by omega) hn (fun _ hf => mem_powerset.mp (mem_filter.mp hf).1)
    hq hp hp' (h _ (mem_powerset.mp hJ) hΔ hρ)

end
end Flagship.Containers.Routing.Universality.Pivot
