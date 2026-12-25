import MixGlobal
import RoundDeletion

/-!
# Comparing survival at two intensities
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def coin (t : ℝ) := 1 - exp (-t)

theorem coin_valid (ht : 0 < t) : 0 ≤ coin t ∧ coin t < 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)),
    sub_lt_self _ (exp_pos _)⟩

theorem test_loss (hs : S ⊆ W) (ht : 0 < t)
    (hh : ∀ E ∈ H, ∃ x ∈ E, x ∈ S) :
    loss W (fun _ => coin t) H ≤ t * S.card := by
  let p : V → ℝ := fun _ => coin t
  have hv : Valid p := fun _ => ⟨(coin_valid ht).1,(coin_valid ht).2.le⟩
  have h₀ : exp (-(t*S.card)) = mean W p (fun X => if Disjoint X S then 1 else 0) := by
    rw [absent hs]
    simp only [p,coin,sub_sub_cancel,prod_const,←Real.exp_nat_mul]
    congr 1
    ring
  have h₁ : exp (-(t*S.card)) ≤ prob W p (free H) := by
    rw [h₀]
    refine compare hv fun X _ => ?_
    by_cases hd : Disjoint X S
    · have he : free H X := by
        intro E hm h
        obtain ⟨x,hx,hs'⟩ := hh E hm
        exact disjoint_left.mp hd (h hx) hs'
      simp [hd,he]
    simp only [hd,if_false]
    split <;> norm_num
  have h₂ := Real.log_le_log (exp_pos _) h₁
  rw [log_exp] at h₂
  unfold loss
  exact neg_le.mp h₂

theorem ratio (ht : 0 < t) (hs : 0 < s) (hx : X ⊆ W) :
    weight (fun _ => coin t) W X ≤
      exp ((s-t)*W.card+(t+1/s)*X.card) * weight (fun _ => coin s) W X := by
  have he (z : ℝ) : weight (fun _ => coin z) W X =
      exp (-(z*W.card)) * (exp z - 1)^X.card := by
    simp only [weight,coin,sub_sub_cancel,prod_const]
    rw [show 1-exp (-z) = exp (-z)*(exp z-1) by
          rw [mul_sub,←exp_add,neg_add_cancel,exp_zero,mul_one],mul_pow,
        mul_right_comm,←pow_add,card_sdiff_of_subset hx,Nat.add_sub_of_le (card_le_card hx),
        ←exp_nat_mul]
    ring_nf
  have h₁ : 0 ≤ exp s-1 := sub_nonneg.mpr (one_le_exp_iff.mpr hs.le)
  have h₂ : exp t-1 ≤ exp (t+1/s) * (exp s-1) := by
    have hs' : 1 ≤ exp (1/s) * (exp s-1) := by
      have h := mul_le_mul (show 1/s ≤ exp (1/s) by linarith [add_one_le_exp (1/s)])
        (show s ≤ exp s-1 by linarith [add_one_le_exp s]) hs.le (exp_pos _).le
      rwa [one_div,inv_mul_cancel₀ hs.ne',←one_div] at h
    rw [exp_add,mul_assoc]
    nlinarith [exp_pos t]
  rw [he,he]
  have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp_iff.mpr ht.le)) h₂ X.card
  refine (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow,←exp_nat_mul,←mul_assoc,←mul_assoc,←exp_add,←exp_add]
  ring_nf

end
end Flagship.Containers.Routing.Rounding.Mixture
