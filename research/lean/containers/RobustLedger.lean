import RobustStep

/-!
# Working estimates for repeated halvings
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

def remaining (h k : ℕ) : ℝ := (1/2:ℝ)^h - (1/2:ℝ)^(h+k+1)

def toll (h k : ℕ) : ℝ := (1/2:ℝ)^(h+k+2)

theorem toll_pos (h k : ℕ) : 0 < toll h k := by unfold toll; positivity

theorem balance (h k : ℕ) :
    remaining h (k+1) = toll h k + remaining h k := by
  unfold remaining toll
  rw [show h+(k+1)+1 = h+k+2 by omega,show h+k+2 = h+k+1+1 by omega,pow_succ]
  ring

theorem rem_zero (h : ℕ) : 0 < remaining h 0 := by
  rw [remaining,add_zero,pow_succ]
  have hp : 0 < (1/2:ℝ)^h := by positivity
  linarith

theorem pay_retry (hh : 0 < h) (k : ℕ) :
    (1/2:ℝ)^(8*(h*2^k)) / toll h k ≤ (1/2:ℝ)^(h+1) := by
  rw [div_le_iff₀ (toll_pos h k),toll,← pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have h₁ : h ≤ h*2^k := Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)
  have h₂ : k < h*2^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ hh)
  omega

def ceilingP (h k m : ℕ) : ℝ := ((2:ℝ)^(2*h))^k * ((1/2:ℝ)^h)^m

theorem pos_ceiling (h k m : ℕ) : 0 < ceilingP h k m := by unfold ceilingP; positivity

theorem begin_ceiling (h k : ℕ) : 1 ≤ ceilingP h k 0 := by
  rw [ceilingP,pow_zero,mul_one]
  exact one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem add_retry (hh : 0 < h) (k m : ℕ) :
    ceilingP h k m + ceilingP h (k+1) m * (1/2:ℝ)^(h+1) ≤
      ceilingP h (k+1) (m+1) := by
  have h₂ : (2:ℝ) ≤ 2^h := le_self_pow₀ (by norm_num) hh.ne'
  have he : (2:ℝ)^(2*h) * (1/2:ℝ)^h = 2^h := by
    rw [two_mul,pow_add,one_div,inv_pow]
    field_simp
  have hh₁ : ceilingP h (k+1) m * (1/2:ℝ)^h = ceilingP h k m * 2^h := by
    unfold ceilingP
    rw [pow_succ]
    conv_rhs => rw [← he]
    ring
  have hh₂ : ceilingP h (k+1) (m+1) = ceilingP h (k+1) m * (1/2:ℝ)^h := by
    rw [ceilingP,ceilingP,pow_succ _ m,mul_assoc]
  rw [hh₂,pow_succ _ h,← mul_assoc,hh₁]
  linarith [mul_le_mul_of_nonneg_left h₂ (pos_ceiling h k m).le]

end
end Flagship.Containers.Routing
