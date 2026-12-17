import MarkedCipher

/-!
# A marked switching bound independent of the number of vertices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


theorem cipher_bound (hA : ranked A W k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ α) (ha : q ≤ a) :
    (∑ T ∈ (freed H W Y P).powerset,
      ∑ _ ∈ (found A (Y ∪ insert v T)).powerset, fare H W p a q α s Y P T) ≤
       2^k * (tilt H W p a Y * α^s * q) := by
  let b := tilt H W p a Y * α^s * q
  let J := freed H W Y P
  have hb : 0 ≤ b := by unfold b tilt;positivity
  have hr : ∀ E ∈ A, E.card ≤ k := fun E he => (hA E he).2.2
  calc
    _ ≤ ∑ T ∈ J.powerset, (2:ℝ)^k * (b / Real.exp (a*J.card) * q^T.card) := by
      apply sum_le_sum
      intro T _
      rw [sum_const, nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (found_size hr _)) (fare_nn hp hq hu)
    _ ≤ _ := by
      rw [←mul_sum,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (released_cost hq ha J) (by positivity :
        0 ≤ b / Real.exp (a*J.card))).trans_eq (div_mul_cancel₀ b (Real.exp_pos _).ne')

theorem receive (hr : ∀ E ∈ H, E.card ≤ r) (hA : ranked A W k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ α) (ha : q ≤ a) :
    (∑ z ∈ signals H A W Y j, fare H W p a q α s Y z.2.1 z.2.2.1) ≤
      (blocked H W Y).card * (feeCount r j * (2^k * (tilt H W p a Y * α^s * q))) := by
  simp only [signals,sum_sigma]
  rw [←nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro v _
  have hm := scripts_card (Y := Y) (j := j) (v := v) hr
  refine (sum_le_card_nsmul _ _ _ (fun P _ => cipher_bound (H := H)
    (Y := Y) (v := v) (P := P) (s := s) hA hp hq hu ha)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by unfold tilt; positivity)

theorem marked_switch (hr : ∀ E ∈ H, E.card ≤ r) (ha : A ⊆ H) (hA : ranked A W k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ α) (hl : α ≤ 1) (hv : q ≤ p*α)
    (ht : q ≤ a) (hs : k-s = 1 ∨ k-s ≤ s) :
    (∑ X ∈ inputs H W, tilt H W p a X * bill q (delayed H A X s)) ≤
    (2^k * α^s * feeCount r (k-s)) *
      ∑ Y ∈ inputs H W, tilt H W p a Y * (q * (blocked H W Y).card) := by
  refine (send ha hA hp hq hu hl hv (hq.trans ht) hs).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun Y _ => ?_
  exact (receive (Y := Y) (s := s) (j := k-s) hr hA hp hq hu ht).trans_eq (by ring)

end
end Flagship.Containers.Routing
