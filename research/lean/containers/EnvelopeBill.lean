import EnvelopeCode

/-!
# Aggregating all record lengths at a given output
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
theorem estimate (hq : 0 ≤ q) (hp : 0 < p) (ht : 0 ≤ t) (ha : 0 ≤ a) (hr : ranked H W k)
    (hm : j*(m-1) ≤ k) (hx : 2*(q*(labelsAt H W Y t p).card) ≤ 2^j*k) :
    ∑ u ∈ book H W Y t p m, weight H W a t p Y * ((1/128:ℝ)^k * q^u.1.card) ≤
    (1/16:ℝ)^k * (weight H W a t p Y * (q*(labelsAt H W Y t p).card)) := by
  have hw := weight_nn ha ht hp H W Y
  let N := labelsAt H W Y t p
  rw [book,sum_sigma]
  calc
    _ ≤ ∑ T ∈ labels N m, (weight H W a t p Y * ((1/128:ℝ)^k * 2^k)) * q^T.card := by
      refine sum_le_sum fun T _ => ?_
      dsimp only
      rw [sum_const,nsmul_eq_mul,card_powerset]
      push_cast
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (found_size (fun E he => (hr E he).2.2) _)) (by positivity :
            0 ≤ weight H W a t p Y * ((1/128:ℝ)^k * q^T.card))).trans_eq ?_
      ring
    _ ≤ (weight H W a t p Y * ((1/128:ℝ)^k * 2^k)) * (4^k * (q*N.card)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (lengths hq hm hx) (by positivity)
    _ = _ := by
      rw [show (1/16:ℝ) = (1/128)*2*4 by norm_num,mul_pow,mul_pow]
      unfold N;ring


theorem fits (hp : 0 < p) (ht : p/2 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hq : 0 < q) (hv : 8192*q ≤ p) (hh : 512*M ≤ 2^j*k)
    (hy : Y ∈ window H W t p (M*(p/q)+4*k)) :
    2*(q*(labelsAt H W Y t p).card) ≤ 2^j*k := by
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  have hl := (mem_filter.mp hy).2
  have hb := price_gate hp ht (ht'.trans hu) hl hq.le W
  have hr : q/p * (M*(p/q)) = M := by field_simp
  have hw : q/p ≤ 1/8192 := (div_le_iff₀ hp).mpr (by linarith)
  have hx : (1:ℝ)*k ≤ 2^j*k :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have hx' := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) k)
  have hL := mul_le_mul_of_nonneg_left hd (show 0 ≤ q/p by positivity)
  linarith

theorem factor (hk : 2 ≤ k) : 128*(1/16:ℝ)^k ≤ 2*(1/2:ℝ)^k := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hk
  rw [show (1/16:ℝ)=(1/8)*(1/2) by norm_num,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end Flagship.Containers.Routing.Envelope
