import PinCollision

/-!
# Many rooted images are suitable at both required sizes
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

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

def pool (G : Host n) (d : ℕ) (v : Fin n) (j s t : ℕ) :=
  (above j {v}).filter fun Z => rich G d Z s ∧ rich G d Z t

theorem joint (hj : 0 < j) (hc : j ≤ n) (hs : 16*j*s ≤ n) (ht : 16*j*t ≤ n)
    (ha : supplied G d v (j+s)) (hb : supplied G d v (j+t)) :
    (above j {v}).card ≤ 8 * (pool G d v j s t).card := by
  let x := (layer n s).card
  let y := (layer n t).card
  let P := above j {v}
  let Q := pool G d v j s t
  let f := fun Z => (options G d Z s).card
  let g := fun Z => (options G d Z t).card
  have hh (Z) (_ : Z ∈ P) :
      4*f Z*y + 4*g Z*x ≤ 5*(x*y) + (if rich G d Z s ∧ rich G d Z t then 3*(x*y) else 0) := by
    have hf : f Z ≤ x := card_filter_le ..
    have hg : g Z ≤ y := card_filter_le ..
    have h₁ := Nat.mul_le_mul_right y hf
    have h₂ := Nat.mul_le_mul_right x hg
    split
    · linarith
    next h =>
      change ¬ (x ≤ 4*f Z ∧ y ≤ 4*g Z) at h
      rcases not_and_or.mp h with h|h
      · linarith [Nat.mul_le_mul_right y (le_of_not_ge h)]
      linarith [Nat.mul_le_mul_right x (le_of_not_ge h)]
  have he := sum_le_sum hh
  rw [sum_add_distrib,←sum_mul,←sum_mul,←Finset.mul_sum,←Finset.mul_sum,
    sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at he
  have hx : 45*(P.card*x)*y ≤ 64*(∑ Z ∈ P, f Z)*y :=
    Nat.mul_le_mul_right y (many_options hj hc hs ha)
  have hy : 45*(P.card*y)*x ≤ 64*(∑ Z ∈ P, g Z)*x :=
    Nat.mul_le_mul_right x (many_options hj hc ht hb)
  have h₀ : 1 ≤ 16*j := by omega
  have hp : 0 < x := layer_pos ((Nat.le_mul_of_pos_left _ h₀).trans hs)
  have hq : 0 < y := layer_pos ((Nat.le_mul_of_pos_left _ h₀).trans ht)
  change 4*(∑ Z ∈ P, f Z)*y + 4*(∑ Z ∈ P, g Z)*x ≤ P.card*(5*(x*y))+Q.card*(3*(x*y)) at he
  change P.card ≤ 8*Q.card
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  linarith [Nat.zero_le (Q.card*x*y)]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
