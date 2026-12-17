import OrderShare

/-!
# Charging a data-dependent set against the independent reserve
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

def charge (W : Finset V) (bill : Finset V → Finset (Finset V) → Finset V)
    (B F : Finset V) (P : Finset (Finset V)) :=
  ∑ v ∈ W, mark (v ∈ F) * mark (v ∈ bill (B ∪ F) P)

theorem charge_sum (W : Finset V) (p q : ℝ)
    (bill : Finset V → Finset (Finset V) → Finset V) :
    mixed W p q (charge W bill) =
      ∑ v ∈ W, coin W p fun B => coin W q fun F =>
        mark (v ∈ F) * mean W (fun P => mark (v ∈ bill (B ∪ F) P)) := by
  unfold mixed charge
  simp_rw [mean_sum _ _ (fun v P => mark (v ∈ _) * mark (v ∈ bill _ P)),mean_mul]
  simp_rw [coin_sum _ _ q (fun v F => mark (v ∈ F) *
    mean W (fun P => mark (v ∈ bill (_ ∪ F) P)))]
  exact coin_sum W W p (fun v B => coin W q fun F => mark (v ∈ F) *
    mean W (fun P => mark (v ∈ bill (B ∪ F) P)))

theorem charge_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1)
    (ha : 0 ≤ a) (ht : q ≤ a * p) (W : Finset V)
    (bill : Finset V → Finset (Finset V) → Finset V)
    (g : Finset V → ℝ) (hg : ∀ X ⊆ W, ∀ P, Run W P → ((bill X P).card:ℝ) ≤ g X) :
    mixed W p q (charge W bill) ≤ a * coin W (p+q-p*q) g := by
  rw [charge_sum]
  let cost (v : V) (X : Finset V) := mean W fun P => mark (v ∈ bill X P)
  have h (v : V) (X : Finset V) : 0 ≤ cost v X := by
    rw [←mean_const W 0]
    exact mean_order fun _ _ => mark_nonneg _
  refine le_trans (sum_le_sum fun v hv' => reserve_density hp hu hq hv ha ht hv' (cost v) (h v)) ?_
  rw [←mul_sum,←coin_sum]
  obtain ⟨hl,_,_,hu'⟩ := combine hp hu hq hv
  refine mul_le_mul_of_nonneg_left (coin_mono hl hu' fun X hx => ?_) ha
  unfold cost
  rw [←mean_sum W W (fun v P => mark (v ∈ bill X P)),←mean_const W (g X)]
  refine mean_order fun P hP => ?_
  rw [sum_mark]
  exact le_trans (Nat.cast_le.mpr (card_le_card (fun v hv' => (mem_filter.mp hv').2)))
    (hg X hx P hP)

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
