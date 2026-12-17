import PinAsymptotic

/-!
# All three independent additions fit in one vanishing reserve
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

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

variable {τ : Fin n → Fin n}

variable {σ : Fin m ↪ Fin n}

theorem seed_cost (hd : 3 ≤ d) (hn : 0 < n) :
    strength (rho d) (seed d) n ≤ rate n (exponent d + gap d) := by
  unfold strength rate
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
  rw [neg_div,gap_eq]
  unfold seed
  linarith [min_le_left (gap d) (breakPoint d),gap_pos hd]

theorem cost_bound (hx : 0 < x) (hy : x < y) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < 2*m → m ≤ n →
      Universality.scale m * rate m y ≤ rate n x ∧ rate m y ≤ rate n x := by
  filter_upwards [linear_rates (by norm_num : (0:ℝ) < 1/2) hx (sub_pos.mpr hy)] with n hh
  intro m hm hm'
  have hc : (n:ℝ) < 2*m := by exact_mod_cast hm
  have hs := hh m (by linarith)
  rw [add_sub_cancel] at hs
  have h₁ : (Universality.scale m:ℝ) ≤ Universality.scale n := by
    exact_mod_cast (show Universality.scale m ≤ Universality.scale n by
      have := log_smaller hm';unfold Universality.scale;omega)
  have h₂ : (1:ℝ) ≤ Universality.scale n := by
    exact_mod_cast (show 1 ≤ Universality.scale n by unfold Universality.scale;omega)
  exact ⟨(mul_le_mul_of_nonneg_right h₁ (rate_pos (by omega) _).le).trans hs,
    (le_mul_of_one_le_left (rate_pos (by omega) _).le h₂).trans hs⟩

theorem reserve (hΔ : 2 ≤ Δ) :
    let d := Δ+1
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < 2*m → m+1 ≤ n →
      Universality.scale m * sprinkleRate m d (breakPoint d) +
        (strength (rho d) (seed d) (m+1) + rate (m+1) (exponent d+gap d)) ≤
        Hit.budgetRate n Δ (allocation d) := by
  intro d
  have hd : 3 ≤ d := by unfold d;omega
  have ht := tiny_pos hd
  have hx : 0 < exponent d := by unfold exponent;positivity
  have h₁ := cost_bound (add_pos hx ht.1) (add_lt_add_right ht.2.1 (exponent d))
  have h₂ := cost_bound (add_pos hx ht.1) (add_lt_add_right ht.2.2 (exponent d))
  filter_upwards [h₁,h₂,eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hn
  intro m hm hm'
  have hh := (h₁ m hm (by omega)).1
  have hh' := (h₂ (m+1) (by omega) hm').2
  have hf := (seed_cost hd (Nat.succ_pos m)).trans hh'
  have hb : (0:ℝ) < d.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have he : allocation d / (2*(d.choose 2:ℝ)) = tiny d := by unfold allocation;field_simp
  have hl : (3:ℝ) ≤ Universality.scale n := by
    exact_mod_cast (show 3 ≤ Universality.scale n by unfold Universality.scale;omega)
  have hr := rate_pos hn (exponent d+tiny d)
  change _ ≤ Universality.scale n * rate n (exponent d+allocation d/(2*(d.choose 2:ℝ))) +
    rate n (exponent d+margin d)
  rw [he]
  unfold sprinkleRate
  linarith [mul_le_mul_of_nonneg_right hl hr.le,rate_pos hn (exponent d+margin d)]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
