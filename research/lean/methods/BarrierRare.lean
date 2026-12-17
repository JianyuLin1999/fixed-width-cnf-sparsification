import BarrierLight

/-!
# A lower bound for the chance of a single large payment
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem skip (ha : 0 ≤ a) (ht : 0 ≤ t) (hp : 0 < p)
    (hc : R ≤ raw H W ∅ t p q s) :
    score H W t p ∅ + op W (odds a) (fun X => quiet H W X t p q s R) ≤
      total H W a t p := by
  rw [op,total,op]
  have he := mem_powerset.mpr (empty_subset W)
  rw [←add_sum_erase _ _ he,←add_sum_erase W.powerset
    (fun X => odds a ^ X.card * score H W t p X) he]
  simp only [card_empty,pow_zero,one_mul,quiet,if_neg hc.not_gt,zero_add]
  apply add_le_add_right
  apply sum_le_sum
  intro X _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (odds_nonneg ha) _)
  split
  · exact le_rfl
  · exact val_nn ht (by positivity) ..

def inverse (k s : ℕ) (z : ℝ) : ℝ := 2048^k*z^(2*s+(k-1-s))

theorem inverse_big (k s : ℕ) (hz : 1 ≤ z) : 1 ≤ inverse k s z :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hz)

theorem Scale.rare (g : Scale W D k s p t a z) (hq : 0 < q) (hb : 0 < b)
    (hc : a ≤ b*q) (hf : R ≤ (z^2/(2*b))^k) :
    light (family W D k s) (W ∪ D) a t p q s R ≤
      Real.exp (-(inverse k s z)⁻¹)*norm (family W D k s) (W ∪ D) a t p := by
  have hh := g.hp
  have ht : 0 ≤ t := by linarith [g.ht]
  have hm : 2*q*W.card ≤ 2*q*(W ∪ D).card := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card subset_union_left)) (by positivity)
  have h₁ := (hf.trans (g.price_level hb hq hc)).trans
    (left_cost g.toParams g.block hq hm)
  rw [plain hh g.top hq le_rfl] at h₁
  have h₂ := skip g.ha.le ht hh (show R ≤ raw (family W D k s) (W ∪ D) ∅ t p q s from h₁)
  have h₃ := g.total_top
  rw [mul_assoc] at h₃
  have hx := inverse_big k s g.hz
  have hy : 0 < inverse k s z := by linarith
  have h₄ := (div_le_iff₀ hy).mpr h₃
  have h₅ := floor g.toParams g.block
  have h₆ := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (inverse k s z)⁻¹)
    (total_pos g.toParams g.ha.le).le
  rw [div_eq_mul_inv] at h₄
  rw [light,norm,law,law,←mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ h₆) (by positivity)
  linarith

end
end Flagship.Containers.Routing.RatioBound.Barrier
