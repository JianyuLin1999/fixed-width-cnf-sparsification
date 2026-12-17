import QuotaBinomial

/-!
# The full price of all large levels in one class
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def cutAt (L q : ℝ) (n : ℕ) := ⌊64*L*(q*n)⌋₊ + 1

theorem cut_high (L q : ℝ) (n : ℕ) : 64*L*(q*n) < cutAt L q n := by
  rw [cutAt,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem cut_low (hL : 1 ≤ L) (hq : 0 < q) (n : ℕ) :
    (cutAt L q n:ℝ) ≤ 64*L*(q*n)+1 := by
  rw [cutAt,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (by have : 0 < L := (by linarith);positivity)) _

theorem scale_up (hx : 1 ≤ x) (hq : 0 ≤ q) (n h : ℕ) :
    x^(h+1) * upper q n (h+1) ≤ (x*q)*n * Real.exp (x*q*n) := by
  have hh := above (mul_nonneg (by linarith : 0 ≤ x) hq) n 1
  rw [layer,Nat.choose_one_right,pow_one,mul_comm (n:ℝ)] at hh
  apply le_trans _ hh
  rw [upper,upper,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Ico (h+1) (n+1) ⊆ Ico 1 (n+1) from
      fun _ h => mem_Ico.mpr ⟨by have := (mem_Ico.mp h).1;omega,(mem_Ico.mp h).2⟩)
    (fun _ _ _ => layer_nn (by have : 0 ≤ x := (by linarith);positivity) _ _))
  apply sum_le_sum
  intro k hk
  rw [layer,layer,mul_pow,mul_left_comm (n.choose k:ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (mem_Ico.mp hk).1) (by positivity)

theorem large_price (hL : 1 ≤ L) (hq : 0 < q) (n : ℕ) :
    upper q n (cutAt L q n+1) ≤ (q*n)/(16*L) := by
  have hl : 0 < L := by linarith
  let h := cutAt L q n
  let v := 64*L
  have hv : 1 ≤ v := by unfold v;linarith
  have hv' : 0 < v := by linarith
  have hh : 1 ≤ h := Nat.succ_pos _
  have he : Real.exp (v*q*n)*(16*L) ≤ v^h := by
    have ht : v*q*n ≤ h := by
      simpa only [v,mul_assoc] using (cut_high L q n).le
    calc
      _ ≤ Real.exp h * (16*L)^h := by
        apply mul_le_mul (Real.exp_le_exp.mpr ht) _ (by positivity) (Real.exp_pos _).le
        exact le_self_pow₀ (by linarith) (by omega)
      _ ≤ _ := by
        rw [show (h:ℝ)=h*(1:ℝ) by ring,Real.exp_nat_mul,←mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        unfold v;nlinarith [Real.exp_one_lt_d9]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < v^(h+1))).mp
  apply le_trans (scale_up hv hq.le n h)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),pow_succ]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ v*q*n by positivity)]

end
end Flagship.Containers.Routing.Profile
