import KeepFixed

/-!
# Strict growth of the finite bound in the available weight
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem finite_ratio_sum (hn : 2 ≤ n) (ht : 0 < t) :
    finiteRatio n t =
    ∑ j ∈ range (n+1), if 2 ≤ j then (n.choose j:ℝ) / n.choose 2 * (t/n)^(j-2) else 0 := by
  have hn' : 0 < n := by omega
  have hc : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  rw [finiteRatio,←tail_full,sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : 2 ≤ j
  · rw [if_pos hj,if_pos hj,model,model]
    have he : (t/n)^j = (t/n)^(j-2) * (t/n)^2 := by rw [←pow_add,Nat.sub_add_cancel hj]
    rw [he]
    field_simp
  simp [hj]

theorem finite_strict (hn : 3 ≤ n) (ha : 0 < a) (hat : a < t) :
    finiteRatio n a < finiteRatio n t := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : a/n < t/n := div_lt_div_of_pos_right hat hn'
  rw [finite_ratio_sum (by omega) ha,finite_ratio_sum (by omega) (ha.trans hat)]
  refine sum_lt_sum (fun j _ => ?_) ⟨3,mem_range.mpr (by omega),?_⟩
  · split
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le _) (by positivity)
    exact le_rfl
  have hc : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hd : (0:ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  norm_num only [show 2 ≤ 3 by decide,↓reduceIte,show 3-2=1 by decide,pow_one]
  exact mul_lt_mul_of_pos_left h (div_pos hd hc)

theorem less_mass (ht : charge q W = t) (ht₀ : 0 < t) (hq : ∀ v, 0 < q v) :
    ∃ a : ℝ, 0 < a ∧ a < t ∧ ∀ u ∈ W, charge q (W.erase u) ≤ a := by
  have hh : W.Nonempty := by
    by_contra hn
    simp [charge,not_nonempty_iff_eq_empty.mp hn] at ht
    exact ht₀.ne ht
  obtain ⟨v,hv,hm⟩ := exists_min_image W q hh
  have hl := single_le_sum (f:=q) (fun i _ => (hq i).le) hv
  change q v ≤ charge q W at hl
  refine ⟨t-q v/2,by linarith [hq v],by linarith [hq v],fun u hu => ?_⟩
  rw [charge,sum_erase_eq_sub hu]
  change charge q W - q u ≤ _
  linarith only [ht,hm u hu,hq v]

end
end Flagship.Containers.Routing.Persistence
