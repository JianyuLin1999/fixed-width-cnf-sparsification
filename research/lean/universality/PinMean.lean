import PinTariff

/-!
# Expected total of prescribed-site tickets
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

def chosen (Z : Finset (Fin n)) (D : ℕ) (U : Finset (Fin n)) (Λ : Finset (Host n)) :=
  Λ.filter (allows Z D U)

def tally (m r Δ : ℕ) (Z : Finset (Fin n)) (Γ : Finset (Host n)) :=
  ∑ C ∈ Γ, charge m r Δ Z C

theorem tally_nn (m r Δ : ℕ) (Z : Finset (Fin n)) (Γ : Finset (Host n)) :
    0 ≤ tally m r Δ Z Γ :=
  sum_nonneg fun _ _ => charge_nn ..

theorem unit_cost (hn : 0 < n) (hr : 0 < r) (hm : m ≤ (K+1)*r) (hs : s ≤ r)
    (hd : 0 < D) (he : 2 ≤ (D:ℝ)*η) (hu : u ≤ 1)
    (hx : overhead (magnify K Δ) * rate n (η/2) ≤ u)
    (hh : C.Nonempty) (hc : C ⊆ pairs n) (ho : locked C Z (α+4*η)) :
    (∑ U ∈ layer n s, if allows Z D U C then charge m r Δ Z C else 0) ≤
      (layer n s).card * u * rate n (α+2*η+η/2)^C.card := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (frequency hn hs hd Z C) (charge_nn m r Δ Z C)).trans ?_
  rw [mul_assoc (↑(layer n s).card : ℝ) u]
  have hi : (α+3*η/2+3*(η/2))*C.card ≤ (request Z D C:ℝ) := by
    rw [show α+3*η/2+3*(η/2)=α+3*η by ring]
    exact request_lower hd he hh hc ho
  have h := (cancellation hn hr hm hh hc Z D Δ).trans (pay hn (card_pos.mpr hh) hi hu hx)
  rw [show α+3*η/2+2*(η/2)=α+2*η+η/2 by ring] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

theorem average (hn : 0 < n) (hr : 0 < r) (hm : m ≤ (K+1)*r) (hs : s ≤ r)
    (hd : 0 < D) (he : 2 ≤ (D:ℝ)*η) (hu : u ≤ 1)
    (hx : overhead (magnify K Δ) * rate n (η/2) ≤ u)
    (hl : Valid Λ) (ho : ∀ C ∈ Λ, locked C Z (α+4*η)) :
    (∑ U ∈ layer n s, tally m r Δ Z (chosen Z D U Λ)) ≤
      (layer n s).card * u * Routing.bill (rate n (α+2*η+η/2)) Λ := by
  unfold tally chosen Routing.bill Fragments.price
  simp only [sum_filter,prod_const]
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun C hc => ?_
  exact unit_cost hn hr hm hs hd he hu hx (hl C hc).1 (hl C hc).2 (ho _ hc)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
