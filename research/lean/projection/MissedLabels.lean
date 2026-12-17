import RarePairs

/-!
# What an independent sample misses

Conditionally on landing in the solution set, the sample is uniform on
the true part of a piece. The estimate counts all sample strings.
-/
namespace Robust
open Finset Typical
open scoped Classical
noncomputable section
variable {X E : Type} [Fintype E] [DecidableEq E] {v : ℕ} {χ J : ℝ}

def unseen (f : X → Finset E) (y : Fin v → X) := (observed f y)ᶜ

theorem miss_prob (f : X → Finset E) (T : Finset X) {e : E}
    (he : e ∉ rare f T χ) (v : ℕ) :
    (((probes v T).filter fun y => e ∈ unseen f y).card:ℝ) ≤
      Real.exp (-(v:ℝ)*χ)*(T.card:ℝ)^v := by
  simp only [unseen,mem_compl,no_hit_count,Nat.cast_pow]
  simp only [rare,mem_filter,mem_univ,true_and,not_le] at he
  have h : ((T.filter (fun x => e ∈ f x)).card:ℝ) + (T.filter (fun x => e ∉ f x)).card = T.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s:=T) (fun x => e ∈ f x)
  have hb : ((T.filter (fun x => e ∉ f x)).card:ℝ) ≤ Real.exp (-χ)*T.card := by
    linarith only [he,h,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-χ))
      (Nat.cast_nonneg (α:=ℝ) T.card)]
  rw [neg_mul,← mul_neg,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

theorem miss_sum (f : X → Finset E) (T : Finset X) (χ : ℝ) (v : ℕ) :
    ∑ y ∈ probes v T, ((unseen f y \ rare f T χ).card:ℝ) ≤
      size E * (Real.exp (-(v:ℝ)*χ)*(T.card:ℝ)^v) := by
  have he (y : Fin v → X) :
      ((unseen f y \ rare f T χ).card:ℝ) =
        ∑ e ∈ (rare f T χ)ᶜ, if e ∈ unseen f y then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,inter_comm,
      sdiff_eq_inter_compl]
  simp_rw [he]
  rw [sum_comm]
  have hu (e) (he' : e ∈ (rare f T χ)ᶜ) :
      ∑ y ∈ probes v T, (if e ∈ unseen f y then (1:ℝ) else 0) ≤
        Real.exp (-(v:ℝ)*χ)*(T.card:ℝ)^v := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact miss_prob f T (mem_compl.mp he') _
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem missed (f : X → Finset E) (T : Finset X)
    (hj : 0 < J) (hm : 2*size E*Real.exp (-(v:ℝ)*χ) ≤ J) :
    (T.card:ℝ)^v ≤
      2*(((probes v T).filter fun y => ((unseen f y \ rare f T χ).card:ℝ) ≤ J).card:ℝ) := by
  rw [← Nat.cast_pow,← card_probes]
  apply half _ _ (fun _ _ => by positivity) hj
  rw [card_probes,Nat.cast_pow]
  linarith only [miss_sum f T χ v,mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ (T.card:ℝ)^v)]

end
end Robust
