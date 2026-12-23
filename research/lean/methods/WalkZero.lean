import WalkSecond

/-!
# The empty and one-survivor probabilities in a row
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

def zero (m : ℕ) : ℝ := 1 / 2^m
def survival (m r : ℕ) := (1-zero m)^r

theorem zero_pos (m : ℕ) : 0 < zero m := by unfold zero; positivity

theorem zero_le (hm : 0 < m) : zero m ≤ 1/2 := by
  unfold zero
  exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')

theorem survive_pos (hm : 0 < m) (r : ℕ) : 0 < survival m r :=
  pow_pos (sub_pos.mpr ((zero_le hm).trans_lt (by norm_num))) r

theorem rare_zero (m : ℕ) : rare m 0 = zero m := by
  unfold rare trial zero
  rw [half_sum,card_univ,Fintype.card_fin]
  congr 1
  rw [sum_eq_single ∅]
  · simp [small]
  · intro b _ hb
    simp [small,hb]
  simp

theorem rare_one (m : ℕ) : rare m 1 = (1+m)*zero m := by
  have hh (S : Finset (Fin m)) :
      small 1 S.card = small 0 S.card + if S.card = 1 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos S.card with h|h
    · simp [small,h]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with he|he
    · norm_num [small,←he]
    have ht : (1:ℝ) < S.card := by exact_mod_cast he
    simp [small,ht.not_ge,(card_pos.mp h).ne_empty,he.ne']
  change trial m (small 1) = _
  rw [trial,half_sum,card_univ,Fintype.card_fin]
  simp_rw [hh]
  rw [sum_add_distrib,←sum_filter,←powersetCard_eq_filter]
  have h₀ := rare_zero m
  rw [rare,trial,half_sum,card_univ,Fintype.card_fin] at h₀
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_one_right,nsmul_eq_mul,
    add_div,h₀]
  unfold zero
  ring

theorem live_mean (m : ℕ) : trial m (passes 0) = 1 - zero m := by
  rw [passes_eq,rare_zero]

end
end Flagship.Containers.Routing.Half.Walk
