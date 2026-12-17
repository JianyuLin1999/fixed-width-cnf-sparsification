import TwoSpokes

/-!
# Every assignment costs strictly above the rate
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

namespace Seven
variable {J : site → Graph site}

def time : ℝ := Real.log 100

theorem time_pos : 0 < time := Real.log_pos (by norm_num)

theorem high : chance time = 99/100 := by
  rw [chance,time,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<100)]
  norm_num

def tariff (m : ℕ) : ℝ :=
  9999/10000 - (9999/10000)*(if m=0 then 1 else 0) - (99/10000)*(if m=1 then 1 else 0)

theorem single_site (hj : Points world net J) (v : site) (hv : v ∈ world) :
    tariff (J v).card ≤ hit (world.erase v) time (spokes (J v) v) := by
  have hh (E) (he : E ∈ J v) : v ∈ E ∧ E.card = 2 ∧ E ⊆ world :=
    ⟨(hj.2 v hv E he).1,((mem_powersetCard.mp (mem_sdiff.mp (hj.2 v hv E he).2).1)).2,
      subset_univ _⟩
  rcases lt_trichotomy 1 (J v).card with ht|ht|ht
  · have he := spoke_two hh ht time_pos.le
    rw [high] at he
    rw [tariff,if_neg (by omega : (J v).card ≠ 0),if_neg ht.ne']
    linarith
  · obtain ⟨E,he⟩ := card_pos.mp (by omega : 0 < (J v).card)
    obtain ⟨x,hx,_,hm⟩ := spoke_exists hh he
    have hu := hit_sub time_pos.le (singleton_subset_iff.mpr hm) (world.erase v)
    rw [sure_edge (singleton_subset_iff.mpr hx),card_singleton,pow_one,high] at hu
    rw [tariff,←ht]
    norm_num
    linarith
  · rw [tariff,show (J v).card = 0 by omega]
    norm_num
    exact hit_nonneg time_pos.le _ _

theorem price (hj : Points world net J) :
    49896/10000 ≤ pressure world time J := by
  have hs : ∑ i ∈ world, tariff (J i).card ≤ pressure world time J := by
    apply le_of_mul_le_mul_left _ (chance_pos time_pos)
    rw [←pressure_cost _ hj,charge_eq,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [star_chance hv (fun E he => (hj.2 v hv E he).1)]
    exact mul_le_mul_of_nonneg_left (single_site hj v hv) (chance_pos time_pos).le
  apply le_trans _ hs
  simp only [tariff,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_boole,seven]
  change 49896/10000 ≤ (7:ℝ)*(9999/10000) -
    9999/10000*((emptyHeads J).card:ℝ) - 99/10000*((lightHeads J).card:ℝ)
  have hz := empty_bound hj
  rcases hz.eq_or_lt with hh | hh
  · have hl : ((lightHeads J).card:ℝ) ≤ 1 := by exact_mod_cast light_bound hj hh
    rw [hh]
    push_cast
    linarith
  have hz' : ((emptyHeads J).card:ℝ) ≤ 1 := by exact_mod_cast (by omega : (emptyHeads J).card ≤ 1)
  have hl : ((lightHeads J).card:ℝ) ≤ 7 := by
    exact_mod_cast (show (lightHeads J).card ≤ 7 by have := low_total J; omega)
  linarith

end Seven



end
end Flagship.Containers.Routing
