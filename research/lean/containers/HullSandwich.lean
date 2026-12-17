import HullGraphPrice
import HullCost

/-!
# The optimized union bound changes behavior between ranks two and three
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem twice (hp : 0 < p) (hp' : p ≤ 1) :
    p/4 ≤ Real.log (1+p) - Real.log (1+p/2) := by
  rw [←Real.log_div (by positivity) (by positivity)]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div,le_sub_comm,div_le_iff₀ (by positivity)]
  nlinarith

theorem graph_floor (hr : ∀ E ∈ H, E.card ≤ 2) (hp : 0 < p) (hp' : p ≤ 1)
    (ht : Covers T H)
    (hm : ∀ A, Covers A H → price (fun _ => p) G ≤ price (fun _ => p) A) :
    price (fun _ => p) G ≤ 8 * Real.log (ordinary T p) := by
  obtain ⟨A,ha,hu⟩ := uniform (fun E he => (ht.2 E he).1) (by positivity : 0 < p/2)
  have hb : Covers A H := by
    constructor
    · intro E hE
      obtain ⟨F,hf,h₁⟩ := ht.1 E hE
      obtain ⟨D,hd,h₂⟩ := ha.1 F hf
      exact ⟨D,hd,h₂.trans h₁⟩
    intro D hd
    obtain ⟨hn,F,hf,h₁⟩ := ha.2 D hd
    obtain ⟨E,hE,h₂⟩ := (ht.2 F hf).2
    exact ⟨hn,E,hE,h₁.trans h₂⟩
  have h₁ : price (fun _ => p) A ≤ 4 * price (fun _ => p/2) A := by
    rw [price,price,mul_sum]
    refine sum_le_sum fun E he => ?_
    obtain ⟨F,hf,hs⟩ := (hb.2 E he).2
    have hk := (card_le_card hs).trans (hr F hf)
    rw [prod_const,prod_const]
    have h : (2:ℝ)^E.card ≤ 4 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
    rw [←mul_pow,show 2*(p/2) = p by ring]
  have h₂ := hu p (by linarith)
  have h₃ : 0 ≤ price (fun _ => p/2) A := sum_nonneg fun E _ => prod_nonneg fun _ _ => by positivity
  have hl : 0 ≤ Real.log (ordinary T (p/2)) :=
    Real.log_nonneg (by rw [←constant];exact poly_one (fun _ => by positivity) _)
  refine (hm A hb).trans (h₁.trans ?_)
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right (twice hp hp') h₃,mul_nonneg hp.le hl]

theorem increase (hp : 0 ≤ p) (G : Graph V) :
    2 * ordinary G p - 1 ≤ ordinary G (2*p) := by
  have h (x : ℝ) : ordinary G x = 1 + ∑ X ∈ (hull G).erase ∅, x^X.card := by
    rw [ordinary,←add_sum_erase _ _ (empty_in G),card_empty,pow_zero]
  rw [h,h]
  have he : 2 * (∑ X ∈ (hull G).erase ∅, p^X.card) ≤
      ∑ X ∈ (hull G).erase ∅, (2*p)^X.card := by
    rw [mul_sum]
    refine sum_le_sum fun X hx => ?_
    have hk := (nonempty_iff_ne_empty.mpr (mem_erase.mp hx).1).card_pos
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  linarith


end Growth
end
end Flagship.Containers.Fragments
