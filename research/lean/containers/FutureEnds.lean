import FutureBlocks

/-!
# Only polynomially many short completions in the available rank budget
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

theorem ending_price (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hu : 2*q ≤ t)
    (hy : Legal H Y) (hm : 0 < m) (hs : S ∈ endings H W Y m) :
    q^m ≤ 2 * (q/t) * D H W t Y := by
  obtain ⟨hh,hz⟩ := mem_filter.mp hs
  obtain ⟨hw,hk⟩ := mem_powersetCard.mp hh
  have he := (pin_fail ht.le hw H Y).trans (one_sub ht.le hy W)
  rw [Z_zero hz,sub_zero,mul_one,hk] at he
  have ha := chance_nn ht.le
  have hp := chance_half ht.le ht'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  calc
    _ = q^l*q := pow_succ q l
    _ ≤ chance t^l * (2 * (q/t) * chance t) := by
      apply mul_le_mul (pow_le_pow_left₀ hq (by linarith) _) _ hq (by positivity)
      have hr := mul_le_mul_of_nonneg_left hp (div_nonneg hq ht.le)
      rw [div_mul_cancel₀ _ ht.ne'] at hr
      linarith
    _ = 2 * (q/t) * chance t^(l+1) := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem ending_total (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hu : 2*q ≤ t)
    (hy : Legal H Y) (hm : 0 < m) (hd : m = drops k j) (hn : W.card ≤ 2^j) :
    (endings H W Y m).card * q^m ≤
      (2:ℝ)^k * (2*(q/t) * D H W t Y) := by
  have hh := D_nn ht.le hy W
  have ho : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  by_cases he : m = 1
  · rw [he,singleton_end,pow_one]
    calc
      _ ≤ (blocked H W Y).card * q := by gcongr; exact card_image_le
      _ = (q/t) * ((blocked H W Y).card*t) := by field_simp
      _ ≤ (q/t) * D H W t Y := mul_le_mul_of_nonneg_left (blocked_cost ht hy W) (by positivity)
      _ ≤ 2 * (q/t) * D H W t Y := by linarith [show 0 ≤ q/t*D H W t Y by positivity]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) ho
  rcases (endings H W Y m).eq_empty_or_nonempty with ho'|⟨S,hS⟩
  · rw [ho',card_empty,Nat.cast_zero,zero_mul]
    positivity
  have hk : m = k/j := by unfold drops at hd;omega
  have hc : (endings H W Y m).card ≤ 2^k := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hn _).trans ?_)
    rw [←pow_mul,hk]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  exact mul_le_mul (by exact_mod_cast hc) (ending_price ht ht' hq hu hy hm hS)
    (by positivity) (by positivity)

end Sprinkle

end
end Flagship.Containers.Routing
