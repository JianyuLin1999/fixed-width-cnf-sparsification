import PivotSecond

/-!
# Integer size conditions including the bounded remainder
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


def fits (d b m s : ℕ) : Prop :=
  s ≤ m ∧ b*(m-s) ≤ 2*m ∧ (m ≤ b*(m-s) ∨ m ≤ 4*b*d)

theorem repair_sizes (hd : 0 < d) (hb : 0 < b)
    (hm : m + t*d = n) (hm' : 2*m ≤ n) (hs : fits d b m s)
    (hh : 8*b*d*d*h ≤ m) (hn : 0 < n) :
    h ≤ t ∧ s + h*d*d ≤ m ∧ 2*h*(n%d) < n ∧ b * (m-s+h*d) ≤ 3*m := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  have hb' : 1 ≤ b := hb
  have hd' : 1 ≤ d := hd
  have hl : h*d ≤ b*(h*d) := Nat.le_mul_of_pos_left _ hb
  have hk : b*(h*d) ≤ b*(h*d*d) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hd)
  have hg : 8 * (b*(h*d*d)) ≤ m := by convert hh using 1; ring
  refine ⟨Nat.le_of_mul_le_mul_right (by omega) hd,?_,?_,?_⟩
  · rcases h₃ with h₃|h₃
    · have hx : h*d*d ≤ m-s := Nat.le_of_mul_le_mul_left (by omega) hb
      omega
    have hx : h = 0 := by
      by_contra! he
      have hu : 8*b*d ≤ 8*b*d*d*h :=
        le_trans (Nat.le_mul_of_pos_right _ hd) (Nat.le_mul_of_pos_right _ (by omega))
      have hv : 0 < b*d := by positivity
      nlinarith
    simp [hx,h₁]
  · have := Nat.mul_le_mul_left (2*h) (Nat.mod_lt n hd).le
    rw [mul_assoc,mul_assoc] at this
    rw [mul_assoc]
    omega
  rw [mul_add]
  omega

end
end Flagship.Containers.Routing.Universality.Pivot
