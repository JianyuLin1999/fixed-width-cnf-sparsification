import CutDeviation

/-!
# Splitting a weighted sum over typical and exceptional pivots
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {f g : A → ℝ} {U : Finset A} {s K L c : ℝ}

theorem upper_sum (hf : UnitWeight f) (hb : (U.card:ℝ) ≤ s)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hh : ∀ x, x ∉ U → g x ≤ K) (hu : ∀ x, g x ≤ L) :
    ∑ x, f x * g x ≤ total f * K + s * L := by
  have h (x : A) : f x*g x ≤ f x*K + if x ∈ U then L else 0 := by
    split_ifs with hx
    · exact (mul_le_mul_of_nonneg_left (hu x) (hf x).1).trans
        ((mul_le_of_le_one_left hl (hf x).2).trans (le_add_of_nonneg_left (mul_nonneg (hf x).1 hk)))
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (hh x hx) (hf x).1
  apply (sum_le_sum fun x _ => h x).trans
  rw [sum_add_distrib,← sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hb hl) _

theorem lower_sum (hf : UnitWeight f) (hb : (U.card:ℝ) ≤ s)
    (hk : 0 ≤ K) (hh : ∀ x, x ∉ U → K ≤ g x) (hu : ∀ x, 0 ≤ g x) :
    (total f-s)*K ≤ ∑ x, f x*g x := by
  have h (x : A) : f x*K - (if x ∈ U then K else 0) ≤ f x*g x := by
    split_ifs with hx
    · exact (sub_nonpos.mpr (mul_le_of_le_one_left hk (hf x).2)).trans (mul_nonneg (hf x).1 (hu x))
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (hh x hx) (hf x).1
  apply le_trans _ (sum_le_sum fun x _ => h x)
  rw [sum_sub_distrib,← sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,sub_mul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hb hk)

def margin (c s : ℝ) (n : ℕ) := (2*c)^n*s

theorem margin_bounds (hc : 1 ≤ c) (hs : 0 < s) (n : ℕ) :
    0 ≤ margin c s n ∧ s + c*margin c s n ≤ margin c s (n+1) ∧
    s*c^n ≤ margin c s (n+1) ∧ margin c s n ≤ margin c s (n+1) := by
  have hc' := zero_lt_one.trans_le hc
  have h1 : 1 ≤ 2*c := by linarith
  have h2 : s ≤ margin c s n := le_mul_of_one_le_left hs.le (one_le_pow₀ h1)
  have h3 := hs.le.trans h2
  have h4 := le_mul_of_one_le_left h3 hc
  have h5 : s*c^n ≤ margin c s n := by
    rw [margin,mul_comm s]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc'.le (by linarith) _) hs.le
  have he : margin c s (n+1) = 2*(c*margin c s n) := by rw [margin,pow_succ,margin]; ring
  exact ⟨h3,by linarith,by linarith,by linarith⟩

end
end Robust.Mixing
