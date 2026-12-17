import PivotalFormula

/-!
# Uniform bounds including zero odds
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem coeff (hk : k ≤ n) :
    ((n.choose (k+1)):ℝ) * ((k:ℝ)+1) = n.choose k * ((n:ℝ)-k) := by
  have h := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (Nat.choose_succ_right_eq n k)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk] using h

theorem denom_pos (hr : 0 < r) (hw : 0 ≤ w) (n : ℕ) : 0 < denom n r w := by
  refine sum_pos' (fun i _ => by positivity) ?_
  exact ⟨0,mem_range.mpr hr,by simp⟩

theorem denom_bound (hk : k < n) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hh : (k:ℝ)+1 ≤ d*(n-k:ℝ)) :
    denom n (k+1) w ≤ (n.choose k:ℝ)*(w+d)^k := by
  induction k with
  | zero => simp [denom]
  | succ k ih =>
    push_cast at hh
    have ht : k < n := by omega
    have hr : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast ht)
    have hh' : (k:ℝ)+1 ≤ d*(n-k:ℝ) := by linarith
    have hu : (n.choose k:ℝ) ≤ n.choose (k+1) * d := by
      apply le_of_mul_le_mul_right _ hr
      rw [←coeff (k:=k) (Nat.le_of_lt ht),mul_assoc]
      exact mul_le_mul_of_nonneg_left hh' (by positivity)
    have hl := (ih ht hh').trans (mul_le_mul_of_nonneg_right hu (by positivity))
    have hle : w^(k+1) ≤ (w+d)^k*w := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (by linarith) _) hw
    rw [denom,sum_range_succ]
    refine (add_le_add hl (mul_le_mul_of_nonneg_left hle
      (show (0:ℝ) ≤ n.choose (k+1) by positivity))).trans_eq ?_
    ring

end Pivotal

end
end Flagship.Containers.Routing
