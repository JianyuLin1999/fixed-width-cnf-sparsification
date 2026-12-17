import HeredityInduct

/-!
# Above the ceiling, a full halving costs one exposure
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem double_step (hr : ranked H W (2*k)) (hm : 0 < M) (hk : M ≤ k)
    (hq : 0 < q) (hp : 0 < p) (ha : 32*q ≤ a) (hu : 0 ≤ t)
    (hb : M*p ≤ a*2^k)
    (ih : ∀ A : Graph V, ranked A W k → Goal A W t p q M (allowance M i)) :
    Goal H W (a+t) p q M (allowance M (i+1)) := by
  obtain ⟨G,hg,hmin⟩ := optimum hr.base q
  have hi : 1 ≤ allowance M i := by unfold allowance;linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) i) hm.le]
  have hi' : 0 < allowance M i := by linarith
  have ha' : 0 < a := by linarith
  refine ⟨G,hg,?_⟩
  rw [raise]
  by_cases hd : D H W (a+t) ∅ ≤ M
  swap
  · refine (min_le_left ..).trans ?_
    have h₁ : 1 ≤ allowance M i + 1/M := hi.trans (le_add_of_nonneg_right (by positivity))
    have h₂ : q/p ≤ (allowance M i+1/M)*(q/p) := le_mul_of_one_le_left (by positivity) h₁
    rw [mul_comm M]
    exact mul_le_mul h₂ (le_of_not_ge hd) hm.le (by positivity)
  have h₀ : D H W ((1:ℕ)*a+t) ∅ ≤ ((1:ℕ):ℝ)*k := by simpa using hd.trans hk
  obtain ⟨X,_,hx,hc⟩ := Square.select hr hq ha hu (by decide) h₀
    (show 0 ≤ M*allowance M i*q by positivity)
  simp only [Nat.cast_one,one_mul] at hc
  obtain ⟨A,hA,hc'⟩ := ih _ (Square.next_rank hr X)
  let B := big H (2*k) X
  have hn : 0 ≤ bill q B := by rw [bill_sum];exact sum_nonneg fun _ _ => pow_nonneg hq.le _
  have h₁ := Square.next_loss hu hx k W
  have h₂ : M*p * (bill q B + allowance M i*(q/p)*D H W t X) ≤
      M*p * ((allowance M i+1/M)*(q/p)*D H W (a+t) ∅) := by
    have h₃ := mul_le_mul_of_nonneg_right hb hn
    calc
      _ = M*allowance M i*q * D H W t X + M*p * bill q B := by field_simp;ring
      _ ≤ (M*allowance M i*q+q)*D H W (a+t) ∅ :=
        (add_le_add le_rfl h₃).trans hc
      _ = _ := by field_simp
  exact (clip_add hq.le hmin (reach hx hA) (hc'.trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ allowance M i*(q/p))))).trans
      (le_of_mul_le_mul_left h₂ (by positivity))

theorem doubles (hr : ranked H W (2^n*r)) (hm : 0 < M) (hr' : M ≤ r)
    (hq : 0 < q) (hp : 0 < p) (ha : 32*q ≤ a) (ht : 0 ≤ t) (hb : M*p ≤ a*2^r)
    (ih : ∀ A : Graph V, ranked A W r → Goal A W t p q M (allowance M i)) :
    Goal H W ((n:ℝ)*a+t) p q M (allowance M (i+n)) := by
  induction n generalizing H with
  | zero => simp only [pow_zero,one_mul] at hr;simpa using ih H hr
  | succ n hn =>
    have ha' : 0 < a := by linarith
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ a,add_assoc,←Nat.add_assoc]
    rw [pow_succ',mul_assoc] at hr
    have hu : r ≤ 2^n*r := Nat.le_mul_of_pos_left _ (by positivity)
    exact double_step hr hm (hr'.trans (Nat.cast_le.mpr hu)) hq hp ha
      (by positivity) (hb.trans (by gcongr;norm_num)) fun A hA => hn hA

end
end Flagship.Containers.Routing.Sprinkle.Heredity
