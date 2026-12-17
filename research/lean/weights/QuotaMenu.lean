import QuotaLater

/-!
# Independent labels for every possible threshold in a class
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

def toll (L q : ℝ) (n j : ℕ) :=
  if j = cutAt L q n then q*n else layer q n j

def fullTail (L q : ℝ) (n j : ℕ) :=
  ∑ u ∈ Ico j (n+1), toll L q n u

theorem toll_nn (hq : 0 ≤ q) (L : ℝ) (n j : ℕ) : 0 ≤ toll L q n j := by
  rw [toll];split
  · positivity
  · exact layer_nn hq ..

theorem tail_eq (hj : cutAt L q n < j) : fullTail L q n j = upper q n j := by
  refine sum_congr rfl fun i hi => ?_
  rw [toll,if_neg (by have := (mem_Ico.mp hi).1;omega)]

theorem cut_inside (hL : 1 ≤ L) (hq : 0 < q) (hT : 1024*L^3*q ≤ p) (hu : p ≤ 1)
    (hn : 1 ≤ n) : cutAt L q n ≤ n := by
  have hl : 0 < L := by linarith
  have h : 64*L*q < 1 := by
    have hb := le_self_pow₀ hL (by norm_num : (3:ℕ) ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right hb hq.le]
  rw [cutAt,Nat.succ_le_iff,Nat.floor_lt (by positivity)]
  rw [←mul_assoc]
  exact mul_lt_of_lt_one_left (by exact_mod_cast hn : 0 < (n:ℝ)) h

theorem at_cut (hj : cutAt L q n ≤ n) :
    fullTail L q n (cutAt L q n) = q*n + upper q n (cutAt L q n+1) := by
  rw [←tail_eq (Nat.lt_succ_self _),fullTail,fullTail]
  rw [sum_eq_sum_Ico_succ_bot (show cutAt L q n < n+1 by omega)]
  rw [toll,if_pos rfl]

omit [DecidableEq V] in
theorem later_level (hL : 1 ≤ L) (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q)
    (hT : 1024*L^3*q ≤ p) (hj : cutAt L q W.card < j) :
    miss W p j ≤ Real.exp (-(strength p q L*upper q W.card j)) := by
  cases j with
  | zero => omega
  | succ j =>
    rcases le_total (3*(j:ℝ)) (p*W.card) with he|he
    · exact common hL hp hu hq (by omega) he
    have hs : 1024*q ≤ p := by
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=3)) hq.le]
    have hh : 0 ≤ upper q W.card (j+1) := sum_nonneg fun _ _ => layer_nn hq.le ..
    have hb := (mul_le_mul_of_nonneg_right (strength_le hL hp hq) hh).trans (rare_level hp hq hs he)
    exact le_trans (by linarith [mass hp.le W (j+1)]) (Real.one_sub_le_exp_neg _)

end
end Flagship.Containers.Routing.Profile
