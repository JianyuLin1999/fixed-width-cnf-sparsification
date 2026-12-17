import SquareChoice
import PivotalTrade

/-!
# A geometric schedule with total cost at most five times the initial parameter
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


def trials (h i : ℕ) := 2*h / 2^i + 1
def total (h i : ℕ) := ∑ j ∈ range i, trials h j

theorem enough (h i : ℕ) : 2*(h:ℝ)^2 ≤ (trials h i:ℝ) * (↑(2^i*h:ℕ):ℝ) := by
  have hc : 2*h ≤ 2^i * trials h i := (Nat.lt_mul_div_succ _ (by positivity)).le
  have h' : 2*h^2 ≤ trials h i * (2^i*h) := by
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right h hc
  exact_mod_cast h'

theorem cost (h i : ℕ) :
    total h i * 2^i + 4*h ≤ (i+4*h)*2^i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [show total h (i+1) = total h i + trials h i by unfold total;rw [sum_range_succ]]
    unfold trials
    rw [pow_succ]
    nlinarith [Nat.div_mul_le_self (2*h) (2^i)]

theorem total_le (h : ℕ) : (total h h:ℝ) ≤ 5*h := by
  have hc := cost h h
  have h' : total h h ≤ 5*h := le_of_mul_le_mul_right
    (le_trans (Nat.le_add_right _ (4*h)) (hc.trans_eq (by ring))) (by positivity : 0 < 2^h)
  exact_mod_cast h'

theorem premium (hh : 12 ≤ h) (hk : h ≤ k) : 16 * (h:ℝ)^2 ≤ 2^k := by
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  clear hk
  induction h,hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ (2:ℝ) h,Nat.cast_succ]
    have hu : (12:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith

theorem reserve (hq : 0 < q) (hh : 12 ≤ h) (ht : 512*h*q ≤ t) (hb : t/2 ≤ b)
    (hr : ranked H W h) :
    ∃ G, Covers G H ∧ t * bill q G ≤ 3*q*D H W b ∅ := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hb' : 0 < b := by linarith
  have hx : Real.exp (1/4) ≤ 4/3 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).trans ?_
    norm_num
  have hp : ((h:ℝ) + (t/(3*q)) * (Real.exp (1/4) - 1)) * q ≤ 1/4 * b := by
    rw [add_mul,mul_right_comm (t/(3*q)),show t/(3*q)*q=t/3 by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left hx ht'.le]
  obtain ⟨G,hg,hu⟩ := Pivotal.trade hr (by omega) hq (by norm_num) (by positivity) hp
  refine ⟨G,hg,?_⟩
  rw [start_loss hr.base hb'.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (3*q)] at hu
  exact hu

end
end Flagship.Containers.Routing.Square
