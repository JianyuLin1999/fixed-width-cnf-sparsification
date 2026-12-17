import PivotVariance

/-!
# Uniform bounds for the cost of duplicating a witness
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


def fade (n Δ : ℕ) := rate n (decay (Δ+1))

def overlapError (n Δ : ℕ) := (2:ℝ)^(Δ+1)*fade n Δ

theorem fade_zero (Δ : ℕ) : Tendsto (fun n => fade n Δ) atTop (𝓝 0) :=
  rate_vanish (decay_pos (Nat.succ_pos _))

theorem overlap_zero (Δ : ℕ) : Tendsto (fun n => overlapError n Δ) atTop (𝓝 0) := by
  simpa only [mul_zero,overlapError] using (fade_zero Δ).const_mul ((2:ℝ)^(Δ+1))

theorem power_thin (hΔ : 2 ≤ Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ critical n Δ →
      p^((Δ+1).choose 2) ≤ fade n Δ ∧
      (n:ℝ)^(Δ-1) * p^((Δ+1).choose 2) ≤ fade n Δ := by
  let b := (Δ+1).choose 2
  have hb : 0 < b := Nat.choose_pos (by omega)
  let a := (1/2:ℝ) / b
  have ha : 0 < a := by unfold a;positivity
  have hb' : a*b = 1/2 := div_mul_cancel₀ _ (by positivity)
  have hd : decay (Δ+1) ≤ 1/2 := by
    rw [decay,div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) Δ]
  filter_upwards [root_upper hΔ ha (by norm_num : (0:ℝ) ≤ 1),
    eventually_gt_atTop (0:ℕ)] with n hh hn
  intro p hp hp'
  rw [one_mul,Real.rpow_add (by positivity)] at hh
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n:ℝ)^(Δ-1) * p^b ≤ fade n Δ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hp'.trans hh) b)
      (by positivity)).trans ?_
    rw [mul_pow]
    change (n:ℝ)^(Δ-1) * (rate n (exponent (Δ+1))^b * ((n:ℝ)^a)^b) ≤ _
    rw [rate_pow hn,←Real.rpow_mul_natCast (by positivity),hb',
      ←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_neg (by positivity),
      ←Real.rpow_add (by positivity),←Real.rpow_add (by positivity),
      Nat.cast_sub (by omega : 1 ≤ Δ),Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  exact ⟨le_trans (le_mul_of_one_le_left (pow_nonneg hp _) (one_le_pow₀ h)) hx,hx⟩

end
end Flagship.Containers.Routing.Universality.Pivot
