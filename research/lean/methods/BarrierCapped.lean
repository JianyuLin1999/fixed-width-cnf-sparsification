import BarrierSchedule

/-!
# A nearly matching schedule with unit steps on small ranks
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem singles (plan : Expansion.Plan M k n) (hk : 1 ≤ k) (hm : M ≤ 2^l) (i : ℕ) :
    Expansion.Plan M (k+i) (n+i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    apply Expansion.Plan.stride (j:=l) ih (by omega) (by omega)
    · rw [Nat.add_sub_cancel_left,Nat.sub_self,mul_zero];omega
    · exact hm.trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ k+i+1 by omega)))

theorem priced_plan (hm : M ≤ 2^l) (h : ℕ) :
    ∃ r, 2^h ≤ r ∧ Expansion.Plan M r (stageCost l h) := by
  induction h with
  | zero => exact ⟨1,by simp,by simpa [stageCost] using Expansion.Plan.first (M:=M)⟩
  | succ h ih =>
    obtain ⟨k,hk,hs⟩ := ih
    have hk' : 1 ≤ 2^h := Nat.one_le_pow _ _ (by norm_num)
    rw [stageCost,sum_range_succ,pow_succ',due]
    by_cases hu : max 1 (l-h) ≤ 2^h
    · rw [min_eq_right hu]
      refine block (by omega) (by positivity) hk hs (hm.trans ?_)
      push_cast
      rw [←pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [min_eq_left (by omega : 2^h ≤ max 1 (l-h))]
      exact ⟨k+2^h,by omega,singles hs (by omega) hm _⟩

theorem count_low (l h : ℕ) : h ≤ stageCost l h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [stageCost,sum_range_succ]
    have ht : 1 ≤ due l h :=
      le_min (Nat.one_le_pow _ _ (by norm_num)) (le_max_left _ _)
    unfold stageCost at ih
    omega

theorem count_high (l h : ℕ) : stageCost l h ≤ steps l h ∧ stageCost l h + 1 ≤ 2^h := by
  induction h with
  | zero => simp [stageCost,steps]
  | succ h ih =>
    rw [stageCost,sum_range_succ,pow_succ,steps,due]
    unfold stageCost at ih
    omega

theorem add_shift (l h c : ℕ) : stageCost (l+c) h ≤ (c+1)*stageCost l h := by
  rw [stageCost,stageCost,mul_sum]
  apply sum_le_sum
  intro i _
  have ht : 1 ≤ due l i :=
    le_min (Nat.one_le_pow _ _ (by norm_num)) (le_max_left _ _)
  have hc : due (l+c) i ≤ c + due l i := by unfold due;omega
  rw [add_mul,one_mul]
  exact hc.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right c ht) _)

end
end Flagship.Containers.Routing.RatioBound.Barrier
