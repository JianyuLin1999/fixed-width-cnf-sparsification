import BarrierGross

/-!
# When the full average estimate cannot hold
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem gross (g : Scale W D k s p t a z) (hb : 0 < b)
    (hq : 0 < q) (hq' : q ≤ a) (hc : a ≤ b*q) (hm : 2*q*W.card ≤ M) :
    z^(k-1-s) * (q*(W ∪ D).card) * total (family W D k s) (W ∪ D) a t p ≤
      (8192*b)^k * left (family W D k s) (W ∪ D) a t p M q s := by
  have hz := g.hz
  have h₁ := total_pos g.toParams g.ha.le
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g.uniform hq') (by positivity)) h₁.le)
  calc
    _ = 2^k * (z^(k-1-s+2) * total (family W D k s) (W ∪ D) a t p) := by
      rw [pow_add];ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (tilt_gap g hb hq hc hm)
        (show 0 ≤ (2:ℝ)^k by positivity))
      rw [←mul_assoc,←mul_pow,show 2*(4096*b)=8192*b by ring]

theorem gap (g : Scale W D k s p t a z) (hb : 0 < b)
    (hq : 0 < q) (hq' : q ≤ a) (hc : a ≤ b*q) (hm : 2*q*W.card ≤ M)
    (hgap : R*(8192*b)^k < z^(k-1-s)) :
    R * (q*(W ∪ D).card) * total (family W D k s) (W ∪ D) a t p <
      left (family W D k s) (W ∪ D) a t p M q s := by
  have hs := g.step
  have hw := g.wide
  have hw' := card_le_card (subset_union_left (s₁:=W) (s₂:=D))
  have hh : 0 < ((W ∪ D).card:ℝ) := by exact_mod_cast (show 0 < (W ∪ D).card by omega)
  have hf := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgap (mul_pos hq hh))
    (total_pos g.toParams g.ha.le)
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (8192*b)^k)).mp
  apply lt_of_eq_of_lt _ (hf.trans_le (gross g hb hq hq' hc hm))
  ring

theorem fails (g : Scale W D k s p t a z) (hb : 0 < b)
    (hq : 0 < q) (hq' : q ≤ a) (hc : a ≤ b*q) (hm : 2*q*W.card ≤ M)
    (hR : 0 ≤ R) (hgap : R*(8192*b)^k < z^(k-1-s)) :
    R * (q/p) * (law (W ∪ D) a (fun X => score (family W D k s) (W ∪ D) t p X *
      debt (family W D k s) (W ∪ D) t p X)) <
    law (W ∪ D) a (fun X => score (family W D k s) (W ∪ D) t p X *
      charge (family W D k s) (W ∪ D) X t p M q s) := by
  have hp := g.hp
  rw [law,law,←mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply lt_of_le_of_lt _ (gap g hb hq hq' hc hm hgap)
  apply le_trans (mul_le_mul_of_nonneg_left (debt_mass g.ha.le g.hp g.early g.top
    (family W D k s) (W ∪ D)) (by positivity))
  exact le_of_eq (by field_simp)

end
end Flagship.Containers.Routing.RatioBound.Barrier
