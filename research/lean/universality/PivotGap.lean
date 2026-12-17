import PivotClique

/-!
# A strict one-density gap in the absence of the exceptional clique
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def rho (d : ℕ) : ℝ := (d:ℝ)/2 - 1/(2*(d:ℝ))

theorem gap_count (hd : 0 < d) (hj : 2 ≤ j) (hh : h ≤ j.choose 2)
    (hk : j = d → h < j.choose 2) (hs : 2*h ≤ j*(d-1)) :
    (h:ℝ) ≤ rho d * ((j:ℝ) - 1) := by
  have he : 2 * h ≤ j*(j-1) := by rw [Nat.choose_two_right] at hh; omega
  have h₁ : 2 * (h:ℝ) ≤ j*((j:ℝ)-1) := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ j)]
    exact_mod_cast he
  have h₂ : 2 * (h:ℝ) ≤ j*((d:ℝ)-1) := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hs
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  unfold rho
  field_simp
  rcases lt_trichotomy j d with h'|h'|h'
  · have ha : (j:ℝ) + 1 ≤ d := by exact_mod_cast h'
    have hb : (d:ℝ) * j ≤ d*d - 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_right hb (by linarith : (0:ℝ) ≤ (j:ℝ)-1)]
  · subst j
    have hc := hk rfl
    rw [Nat.choose_two_right] at hc
    have hg : 2*(h:ℝ)+2 ≤ d*((d:ℝ)-1) := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ d)]
      exact_mod_cast (show 2*h+2 ≤ d*(d-1) by omega)
    linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) d)]
  have ha : (d:ℝ) + 1 ≤ j := by exact_mod_cast h'
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right ha (by linarith : (0:ℝ) ≤ (d:ℝ)-1)]

end
end Flagship.Containers.Routing.Universality.Pivot
