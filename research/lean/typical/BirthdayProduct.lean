import EdgeEnvelope

/-!
# Rounding the reciprocal deletion density and controlling the entire product
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def available (n m : ℕ) := 4*(m:ℝ)/(n:ℝ)^2

theorem base_small (hp : 0 ≤ p) (he : p*j ≤ 1/2) (hi : i ∈ range j) :
    1/2 ≤ line 1 p i := by
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) hp
  unfold line
  linarith

theorem envelope_anti (hq : 0 ≤ q) (hu : q*j ≤ 1/2) (hp : p ≤ q) :
    envelope 1 q j ≤ envelope 1 p j := by
  exact prod_le_prod (fun _ hi => (by norm_num : (0:ℝ) ≤ 1/2).trans (base_small hq hu hi))
    (fun i _ => sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg i)))

theorem envelope_floor (hp : 0 ≤ p) (hu : p*j ≤ 1/2) :
    Real.exp (-(2*(p*j)*j)) ≤ envelope 1 p j := by
  rw [show -(2*(p*(j:ℝ))*j) = (j:ℝ)*(-(2*(p*j))) by ring,Real.exp_nat_mul]
  unfold envelope
  have he : Real.exp (-(2*(p*(j:ℝ))))^(j:ℕ) =
      ∏ _i ∈ range j, Real.exp (-(2*(p*j))) := by rw [prod_const,card_range]
  rw [he]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro i hi
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) hp
  have hb : 0 ≤ p*j := by positivity
  rw [Real.exp_neg,inv_eq_one_div]
  apply (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (2*(p*j)))).trans
  apply le_trans (b:=1-p*j) _ (by unfold line; linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hu)]


theorem reciprocal_round (hp : 0 < p) :
    ∃ k : ℕ, 0 < k ∧ 1/(k:ℝ) ≤ p ∧ p - 1/(k:ℝ) ≤ p^2 := by
  let k := ⌈1/p⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have ht : 1/p ≤ k := Nat.le_ceil _
  have he : (k:ℝ) < 1/p+1 := Nat.ceil_lt_add_one (by positivity)
  have hw : 1/(k:ℝ) ≤ p := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hp).mp ht
  refine ⟨k,hk,hw,?_⟩
  have hx := mul_le_mul_of_nonneg_right he.le hp.le
  rw [add_mul,one_div_mul_cancel hp.ne',one_mul] at hx
  have hv : p - (1:ℝ)/k ≤ p*(1/k) := by
    field_simp
    linarith
  exact hv.trans ((mul_le_mul_of_nonneg_left hw hp.le).trans_eq (by ring))

theorem envelope_round (hp : 0 ≤ p) (hu : p*j ≤ 1/2) (hq : q ≤ p) (hd : p-q ≤ p^2) :
    envelope 1 q j ≤ Real.exp (2*(p*j)^2) * envelope 1 p j := by
  have he (i : ℕ) (hi : i ∈ range j) :
      line 1 q i ≤ Real.exp (2*p^2*j) * line 1 p i := by
    have hl := base_small hp hu hi
    have hz : 0 ≤ line 1 p i := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*p^2*j)) hz)
    have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*p^2*j)
    have hn := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg i)
    have hv := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) (sq_nonneg p)
    unfold line at *
    linarith only [hm,hn,hv]
  have ht (i : ℕ) (hi : i ∈ range j) : 0 ≤ line 1 q i := by
    have hl := base_small hp hu hi
    unfold line at *
    linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg i)]
  apply (prod_le_prod ht he).trans_eq
  rw [prod_mul_distrib,prod_const,card_range,← Real.exp_nat_mul,envelope]
  congr 2
  ring

end
end Typical.Survival
