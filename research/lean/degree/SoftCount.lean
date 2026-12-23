import SoftBand

/-!
# The number of colors reserved for the length classes
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

def startAt (r : ℕ) := height (height r)-3
def colors (r : ℕ) := height r + 4 - startAt r

theorem enough_colors (r : ℕ) : 2 * (tower (startAt r))^2 < colors r := by
  let s := startAt r
  change 2 * (tower s)^2 < height r + 4 - s
  rcases Nat.eq_zero_or_pos s with h|h
  · rw [h,show tower 0 = 1 from rfl]
    omega
  have hh : s + 2 < height (height r) := by unfold s startAt at *;omega
  have hu := high_iff.mp hh
  have h₁ : 2*tower s ≤ tower (s+1) := by
    rw [level]
    have h₂ := positive_level s
    exact (Nat.mul_le_mul_left 2 (root_cap (tower s))).trans_eq
      (by rw [←pow_succ',Nat.sub_add_cancel h₂])
  have h₂ : (tower (s+1))^2 ≤ tower (s+2) := by
    rw [level (s+1)]
    exact square_le (after (by omega))
  have h₃ : 2*(tower s)^2+s < height r := by
    nlinarith [level_floor s,Nat.pow_le_pow_left h₁ 2]
  omega

theorem long_color (he : i ≤ r) (he' : tower (startAt r) < i) :
    height i - startAt r - 1 < colors r := by
  have hh := high_iff.mpr he'
  have hl := mono_height he
  unfold colors
  omega

theorem long_size (he : tower s < i) (hf : tower s < j)
    (hc : height i - s - 1 = height j - s - 1) :
    i ≤ 2^(j-1) := by
  have hi := high_iff.mpr he
  have hj := high_iff.mpr hf
  have h₁ : height i = height j := by omega
  have h₂ : height j - 1 < height j := by omega
  have h₃ := high_iff.mp h₂
  refine (tower_height i).trans ?_
  rw [show height i = height j - 1 + 1 by omega,level]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem index_bound (i s : ℕ) : height i - s - 1 ≤ 2*i^2 := by
  have h := height_le_self i
  have hx : i ≤ 2*i^2 := by
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [h]
    nlinarith
  omega

end
end Flagship.Containers.Routing.Soft.Families
