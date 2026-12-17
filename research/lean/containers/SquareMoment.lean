import PivotalMoment
import FutureEntropy

/-!
# A rank-halving estimate charged only on a failing configuration
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem price_move (hq : 0 < q) (ha : 32*q ≤ a) (hf : k < n) :
    (a * 32^k) * q^n ≤ q * odds a ^ n := by
  have hw : a ≤ odds a := by unfold odds; linarith [Real.add_one_le_exp a]
  have ha' : 0 < a := by linarith
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hf
  calc
    (a * 32^k) * q^(k+1+l) = q * (a * (32*q)^k * q^l) := by
      rw [pow_add,pow_succ,mul_pow]
      ring
    _ ≤ q * (a * a^k * a^l) := by
      gcongr
      linarith
    _ = q * a^(k+1+l) := by rw [pow_add,pow_succ]; ring
    _ ≤ q * odds a ^ (k+1+l) := by gcongr

theorem big_charge (hq : 0 < q) (ha : 32*q ≤ a) (H : Graph V) (X : Finset V)
    (k : ℕ) :
    (a*32^k) * bill q (big H (2*k) X) ≤ q * bill (odds a) (live H X) := by
  rw [bill_sum,bill_sum,mul_sum,mul_sum]
  refine le_trans (sum_le_sum fun F hf => price_move hq ha
    (show k < F.card by have := (mem_filter.mp hf).2;omega)) ?_
  have ho := odds_nonneg (show 0 ≤ a by linarith)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem live_mean (hr : ranked H W (2*k)) (ha : 0 < a) :
    law W a (fun X => okay H X * bill (odds a) (live H X)) ≤
      4^k * (1 - Sprinkle.Z H W a ∅) := by
  have ho : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  rw [Pivotal.moment hr.base ha,div_self ho.ne',start]
  refine le_trans (b := law W a (fun Y => 4^k * (1 - okay H Y))) ?_ ?_
  · refine law_mono ha.le fun Y _ => ?_
    by_cases hl : Legal H Y
    · simp [Pivotal.core,hl,okay]
    have hn : (1+1:ℝ)^(Pivotal.core H Y).card ≤ (1+1:ℝ)^(2*k) :=
      pow_le_pow_right₀ (by norm_num) (Pivotal.size_core hr Y)
    rw [pow_mul,show (1+1:ℝ)^2=4 by norm_num] at hn
    rw [okay,if_neg hl,sub_zero,mul_one]
    linarith
  · rw [law_scale,law_sub' (fun _ => 1) (okay H),law_const]

end
end Flagship.Containers.Routing.Square
