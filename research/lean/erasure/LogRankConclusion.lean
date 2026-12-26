import LogRankAvoidance
import WindowFingerprint

/-!
# The two logarithmic conjectures and the stronger hereditary conclusion
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem estimate (r : ℕ) : Window.Estimate.{u} r (scale r) := by
  intro U _ D A hr q δ p hq _ _ hp hp' hx
  exact density hr hq hp hp' hx

theorem all_prices (r : ℕ) : Window.AllPrices.{u} r (scale r) :=
  (Window.equivalence (scale_pos r)).1.mp (estimate r)

theorem scale_le_log (hr : 2 ≤ r) : scale r ≤ 2^(60:ℕ) * log r := by
  have hn : 1 < r := hr
  have hc : 1 ≤ (Nat.clog 2 r:ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.clog 2 r from Nat.clog_pos (by norm_num) hn)
  have he : (2:ℝ)^(Nat.clog 2 r).pred < r := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num : 1 < (2:ℕ)) hn
  have hl := log_lt_log (by positivity) he
  rw [log_pow] at hl
  have hs : (Nat.clog 2 r : ℝ) ≤ ((Nat.clog 2 r).pred:ℝ)+1 := by
    exact_mod_cast (show Nat.clog 2 r ≤ (Nat.clog 2 r).pred + 1 by rw [Nat.pred_eq_sub_one]; omega)
  have ht : log 2 ≤ log r := log_le_log (by norm_num) (by exact_mod_cast hr)
  rw [scale,max_eq_right hc]
  have h₀ : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₁ := mul_le_mul_of_nonneg_left h₀
    (show (0:ℝ) ≤ (Nat.clog 2 r).pred by positivity)
  have h₂ : (Nat.clog 2 r:ℝ) ≤ 4*log r := by linarith
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^(58:ℕ))).trans_eq (by ring)

theorem conjecture_one_three (r : ℕ) (hr : 2 ≤ r) :
    Window.Estimate.{u} r (2^(60:ℕ)*log r) := by
  intro U _ D A h q δ p hq _ _ hp hp' hx
  exact density h hq ((mul_le_mul_of_nonneg_right (scale_le_log hr) hq.le).trans hp) hp' hx

variable [DecidableEq V] [Fintype V]

theorem cells (hr : ∀ E ∈ H, E.card ≤ r) (hq : 0 < q) (hd : δ < 4) (W : Finset V) :
    Decision.LocalMaps H W q δ (scale r*q) 4 :=
  Window.hereditary (scale_pos r) (estimate r) hq hd hr W

theorem fingerprints (hr : ∀ E ∈ H, E.card ≤ r) (hq : 0 < q)
    (hd : 0 < δ) (hd' : δ < 4) (W : Finset V) :
    Maps H W q δ (4*scale r) :=
  Window.containers (scale_pos r) (estimate r) hq hd hd' hr W

theorem conjecture_five_two (hr : 2 ≤ r) (hh : ∀ E ∈ H, E.card ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ < 1/2) (W : Finset V) :
    Maps H W q δ ((4*2^(60:ℕ))*log r) :=
  Window.logarithmic (by norm_num : (0:ℝ) < 2^(60:ℕ)) conjecture_one_three hr hq hd hd' hh W

end
end Flagship.Containers.Routing.Erasure
