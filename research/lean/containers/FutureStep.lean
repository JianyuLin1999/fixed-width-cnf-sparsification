import SwitchSeries

/-!
# The rank-decreasing step for arbitrary hypergraphs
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

theorem step (hj : 4 ≤ j) (hk : 2 ≤ k) (hs : 1 ≤ s) (hl : s < k)
    (hm : k-s = drops k j) (hn : W.card ≤ 2^j) (hK : k ≤ 2^j)
    (hu : 0 < u) (hq : 0 ≤ q) (hq' : 2*q ≤ u) (ha : 512*q ≤ a)
    (ht : u ≤ t) (ht' : t ≤ 1) (hr : ranked H W k)
    (ih : ∀ A : Graph V, ranked A W s → ∃ G, Covers G A ∧
      bill q G ≤ budget s (2^j) * (q/u) * D A W t ∅) :
    ∃ G, Covers G H ∧ bill q G ≤
      budget k (2^j) * (q/u) * D H W ((↑(4*j:ℕ):ℝ)*a+t) ∅ := by
  obtain ⟨G,hg,hb⟩ := optimum hr.base q
  let z := (2:ℝ)^j
  have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hz' : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have ht₀ := hu.trans_le ht
  have ha₀ : 0 ≤ a := by linarith
  have h₁ : 0 ≤ budget s z := zero_le_one.trans (budget_lower hs hz)
  let b := budget s z * (q/u) * (1+1/(8*z))
  have hav := average ht₀ ht' hj hq (hq'.trans ht) ha hk hm hn hr
  have hbs : 0 ≤ b := by unfold b;positivity
  refine ⟨G,hg,le_trans (mean_transfer (w := bill q G) (b := b) ht₀.le (by omega)
    ha₀ hr.base (by positivity) ?_ hav) ?_⟩
  · intro X hx
    obtain ⟨A,hA,hc⟩ := ih _ (rare_rank H W X t (cutoff j) s)
    refine (hb _ (upgrade hx hA)).trans ((subadd (fun _ => hq) _ _).trans
      (add_le_add le_rfl (hc.trans ?_)))
    have hd := rare_bound (W := W) ht₀.le (by unfold cutoff; positivity) hz
      (by unfold z;exact_mod_cast hn) (cut_small hj) hx s
    exact (mul_le_mul_of_nonneg_left hd (mul_nonneg h₁ (by positivity : 0 ≤ q/u))).trans_eq
      (by unfold b;ring)
  · have he := D_nn (show 0 ≤ (↑(4*j:ℕ):ℝ)*a+t by positivity) hr.base.empty_ok W
    refine mul_le_mul_of_nonneg_right ?_ he
    have hh := budget_step (show (k:ℝ) ≤ z by unfold z;exact_mod_cast hK) hz hl
    calc
      _ ≤ (1/2:ℝ)^k * (q/u) + b := add_le_add
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hq hu ht) (by positivity)) le_rfl
      _ = ((1/2:ℝ)^k + budget s z * (1+1/(8*z))) * (q/u) := by unfold b;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

end Sprinkle

end
end Flagship.Containers.Routing
