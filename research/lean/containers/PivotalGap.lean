import PivotalBinomial

/-!
# A lower estimate simultaneous over all admissible odds
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem secant (k : ℕ) (hw : 0 ≤ w) (hd : 0 < d)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (h₁ : p*x ≤ q-d) (h₂ : (w+d)*x ≤ q-d) :
    p*((1+x)^(k+1)-1)*(w+d)^k ≤ (w+q)^(k+1)-w^(k+1) := by
  let z := (q-d)/(w+d)
  have hw₀ := add_pos_of_nonneg_of_pos hw hd
  have hl : x ≤ z := (le_div_iff₀ hw₀).mpr (by linarith)
  have hs : (∑ i ∈ range (k+1), (1+x)^i)* (p*x) ≤
      (∑ i ∈ range (k+1), (1+z)^i)*(q-d) := by
    have hh := hx.trans hl
    exact mul_le_mul (sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity)
      (by linarith : 1+x ≤ 1+z) i) h₁ (mul_nonneg hp hx)
      (sum_nonneg fun _ _ => by positivity)
  have h : p*((1+x)^(k+1)-1) ≤ ((1+z)^(k+1)-1)*(w+d) := by
    rw [←geom_sum_mul,←geom_sum_mul,add_sub_cancel_left,add_sub_cancel_left,
      mul_assoc _ z,show z*(w+d) = q-d from div_mul_cancel₀ _ hw₀.ne']
    convert hs using 1; ring
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hw₀.le _)).trans ?_
  rw [mul_assoc,←pow_succ',sub_mul,←mul_pow,one_mul,
    show (1+z)*(w+d)=w+q by unfold z; field_simp; ring]
  exact sub_le_sub_left (pow_le_pow_left₀ hw (by linarith : w ≤ w+d) _) _

theorem full_lower (hk : k < W.card) (hw : 0 ≤ w) (hd : 0 < d)
    (hh : (k:ℝ)+1 ≤ d*(W.card-k:ℝ)) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (h₁ : p*x ≤ q-d) (h₂ : (w+d)*x ≤ q-d) :
    (W.card-k:ℝ)*p*((1+x)^(k+1)-1) ≤
      (k+1:ℝ)*avg (powersetCard (k+1) W) W q w := by
  rw [full_formula (Nat.succ_pos _) hk hw,mul_div_assoc',le_div_iff₀
    (denom_pos (Nat.succ_pos _) hw _)]
  have h₀ : 0 ≤ (1+x)^(k+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hr : 0 < (W.card:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  refine (mul_le_mul_of_nonneg_left (denom_bound hk hw hd.le hh) (by positivity)).trans ?_
  rw [←mul_assoc ((k:ℝ)+1),mul_comm ((k:ℝ)+1),coeff hk.le]
  have ht := mul_le_mul_of_nonneg_left (secant k hw hd hp hx h₁ h₂)
    (show 0 ≤ W.card.choose k * (W.card-k:ℝ) by positivity)
  exact le_trans (by ring_nf; exact le_refl _) ht

end Pivotal

end
end Flagship.Containers.Routing
