import ThetaCost

/-!
# Counting all sixteen independent sets exactly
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

theorem legal_op (f : ℕ → ℝ) :
    op world (odds time) (fun X => testFn (Legal net) X * f X.card) =
      f 0 + 7 * 99 * f 1 + 8 * 99^2 * f 2 := by
  have hh : (world.powerset.filter (fun X => Legal net X)) = valid := by
    ext X
    rw [mem_filter,mem_powerset,character,and_iff_right (show X ⊆ world from subset_univ _)]
  have hd : Disjoint (world.powersetCard 1) allowed := by
    apply disjoint_left.mpr
    intro X hx he
    have hm := (mem_powersetCard.mp hx).2
    have ht := pairs.2 X he
    omega
  have h₀ : ∅ ∉ (world.powersetCard 1) ∪ allowed := by
    intro he
    rcases mem_union.mp he with h|h
    · simpa using (mem_powersetCard.mp h).2
    · simpa using pairs.2 _ h
  have hg (C : Graph site) (k : ℕ) (h : ∀ E ∈ C, E.card = k) :
      ∑ X ∈ C, (99:ℝ)^X.card * f X.card = C.card * (99:ℝ)^k * f k := by
    rw [sum_congr rfl (g:=fun _ => (99:ℝ)^k * f k) (fun E he => by rw [h E he]),
      sum_const,nsmul_eq_mul,mul_assoc]
  have ho : odds time = 99 := by
    rw [odds,time,Real.exp_log (by norm_num : (0:ℝ)<100)]
    norm_num
  simp only [op,ho,testFn,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  rw [←sum_filter,hh,valid,sum_insert h₀,sum_union hd,
    hg _ 1 (fun _ h => (mem_powersetCard.mp h).2),hg _ 2 pairs.2,
    card_empty,pairs.1,card_powersetCard,seven]
  norm_num
  ring

theorem instant_small : instant net world time < 4989/1000 := by
  have h₀ : op world (odds time) (testFn (Legal net)) = 79102 := by
    have hh := legal_op (fun _ => 1)
    norm_num at hh
    exact hh
  have h₁ : op world (odds time) (fun X => testFn (Legal net) X * countOn world X) = 157509 := by
    have he : (fun X => testFn (Legal net) X * countOn world X) =
        fun X => testFn (Legal net) X * (X.card:ℝ) := by
      funext X
      rw [countOn,inter_eq_right.mpr (show X ⊆ world from subset_univ _)]
    rw [he,legal_op (fun x => x)]
    norm_num
  have hr : Real.exp time = 100 := Real.exp_log (by norm_num)
  rw [instant,saving,count_mean]
  simp only [accept,law,h₀,h₁,high,seven,hr]
  norm_num

end Seven



end
end Flagship.Containers.Routing
