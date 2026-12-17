import BarrierCoefficient

/-!
# A lower bound for the total cost before optimizing the cover
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem main_bound (g : Scale W D k s p t a z) (hb : 0 < b)
    (hq : 0 < q) (hc : a ≤ b*q) (hm : 2*q*W.card ≤ M) :
    z^(2*k) * base W p t ≤ (2*b)^k * left (family W D k s) (W ∪ D) a t p M q s := by
  have hx := (g.price_level hb hq hc).trans le_rfl
  have h₁ := mul_le_mul_of_nonneg_left hx (base_pos W p t).le
  have h₂ := h₁.trans (main_mass g.toParams g.block hq hm g.ha.le)
  rw [div_pow,mul_div_assoc',div_le_iff₀ (by positivity),mul_comm (base W p t),
    mul_comm _ ((2*b)^k)] at h₂
  rw [pow_mul];exact h₂

theorem tilt_gap (g : Scale W D k s p t a z) (hb : 0 < b) (hq : 0 < q)
    (hc : a ≤ b*q) (hm : 2*q*W.card ≤ M) :
    z^(k-1-s+2) * total (family W D k s) (W ∪ D) a t p ≤
      (4096*b)^k * left (family W D k s) (W ∪ D) a t p M q s := by
  have hh := g.step
  have hh' := g.hz
  apply le_trans (mul_le_mul_of_nonneg_left g.total_top (by positivity))
  calc
    _ = (2048:ℝ)^k * (z^(2*k)*base W p t) := by
      have h : z^(2*k) = z^(k-1-s+2) * z^(2*s+(k-1-s)) := by
        rw [←pow_add]
        congr 1;omega
      rw [h];ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (main_bound g hb hq hc hm)
        (show 0 ≤ (2048:ℝ)^k by positivity))
      rw [←mul_assoc,←mul_pow,show 2048*(2*b)=4096*b by ring]

theorem Scale.uniform (g : Scale W D k s p t a z) (hq : q ≤ a) :
    q*((W ∪ D).card:ℝ) ≤ 2^k * z^2 := by
  have h₁ : (D.card:ℝ) ≤ W.card := by exact_mod_cast g.aux
  have h₂ : ((W ∪ D).card:ℝ) ≤ W.card + (D.card:ℝ) := by exact_mod_cast card_union_le W D
  have h₃ : (2:ℝ) * k ≤ 2^k := by
    have : 2 ≤ k := by have := g.step;omega
    have ha : 2*k ≤ 2^k := by
      clear * - this k
      induction k, this using Nat.le_induction with
      | base => norm_num
      | succ k h ih => rw [pow_succ];omega
    exact_mod_cast ha
  apply le_trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) (W ∪ D).card))
  apply le_trans _ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
  linarith [g.size,mul_le_mul_of_nonneg_left (show ((W ∪ D).card:ℝ) ≤ 2*W.card by
    linarith) g.ha.le]

end
end Flagship.Containers.Routing.RatioBound.Barrier
