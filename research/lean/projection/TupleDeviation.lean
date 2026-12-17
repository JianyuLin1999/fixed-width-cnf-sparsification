import WeightedTuples

/-!
# Quantitative lower-tail estimate for a uniform legal tuple

The loss in the exponent depends linearly on the mean deficiency of
the test. Products across independent blocks then only require the
global average of that deficiency.
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {C : A → A → Prop} {n : ℕ} {c s ξ d : ℝ} {S : Finset A}

theorem Jumbled.count_lower (h : Jumbled C c s) (hsym : ∀ {x y}, C x y → C y x)
    (hc : 1 ≤ c) (hs : 0 < s) (ht : margin c s n ≤ S.card) :
    ((S.card:ℝ)-margin c s n)^n ≤ factor c n * (tuples C n S).card := by
  have hf : UnitWeight (fun _ : A => (1:ℝ)) := fun _ => ⟨zero_le_one,le_rfl⟩
  have ht' : total (on S (fun _ => (1:ℝ))) = S.card := by simp [total_on]
  have h₁ := h.lower hc hs n (hf.on S) (ht.trans ht'.symm.le)
  rw [tuple_sum hsym,ht'] at h₁
  simpa using h₁

theorem Jumbled.exists_tuple (h : Jumbled C c s) (hsym : ∀ {x y}, C x y → C y x)
    (hc : 1 ≤ c) (hs : 0 < s) (ht : margin c s n < S.card) :
    (tuples C n S).Nonempty := by
  have h₁ := (pow_pos (sub_pos.mpr ht) n).trans_le (h.count_lower hsym hc hs ht.le)
  by_contra hn
  simp [not_nonempty_iff_eq_empty.mp hn] at h₁

theorem per_step {x y z : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (ht : z ≤ (1-d)*x) (hl : ξ ≤ 1/2) (hm : y ≤ ξ*x) :
    z+y ≤ Real.exp (4*ξ-d)*(x-y) := by
  have h : 0 ≤ x-y := by linarith only [hm,mul_le_mul_of_nonneg_right hl hx,hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h)
  linarith only [ht,hm,mul_nonneg hd hy,mul_le_mul_of_nonneg_right hl hy]

theorem Jumbled.moment (h : Jumbled C c s) (hsym : ∀ {x y}, C x y → C y x)
    (hc : 1 ≤ c) (hs : 0 < s) (hl : ξ ≤ 1/2) (hm : margin c s n ≤ ξ*S.card)
    {f : A → ℝ} (hf : UnitWeight f) (hd : 0 ≤ d)
    (ht : ∑ x ∈ S, f x ≤ (1-d)*S.card) :
    (∑ z ∈ tuples C n S, ∏ i, f (z i)) ≤
      Real.exp ((n:ℝ)*(4*ξ-d)) * (tuples C n S).card := by
  have h₀ := factor_pos (zero_lt_one.trans_le hc) n
  have hu := h.upper hc hs n (hf.on S)
  rw [tuple_sum hsym,total_on] at hu
  have hx := Nat.cast_nonneg (α:=ℝ) S.card
  have hy := (margin_bounds hc hs n).1
  have hv : margin c s n ≤ S.card :=
    hm.trans (mul_le_of_le_one_left hx (by linarith))
  have ht' := per_step hy hx hd ht hl hm
  have hb := pow_le_pow_left₀
    (add_nonneg (sum_nonneg fun _ _ => (hf _).1) hy) ht' n
  apply le_of_mul_le_mul_left _ h₀
  refine (hu.trans hb).trans ?_
  rw [mul_pow,Real.exp_nat_mul,mul_left_comm (factor c n)]
  exact mul_le_mul_of_nonneg_left (h.count_lower hsym hc hs hv) (by positivity)

end
end Robust.Mixing
