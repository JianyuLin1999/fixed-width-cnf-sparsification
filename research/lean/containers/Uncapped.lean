import FutureInduct

/-!
# Exponential avoidance controlled by the full integral price at arbitrary density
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

def threshold (j l : ℕ) : ℝ := 8192 * (j:ℝ)^2 * l

theorem threshold_min (hj : 4 ≤ j) (hl : 1 ≤ l) : 4 ≤ threshold j l := by
  have h₁ : 4 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  unfold threshold
  exact (show 4 ≤ 8192 * (j:ℝ)^2 by nlinarith).trans
    (le_mul_of_one_le_right (by positivity) h₂)

theorem full_price (hj : 4 ≤ j) (hn : W.card ≤ 2^j)
    (hr : ranked H W r) (hr' : 1 ≤ r) (hl : r < 2^l)
    (hq : 0 < q) (ht : threshold j l * q ≤ t) (ht' : t ≤ 1) :
    ∃ G, Covers G H ∧ t * bill q G ≤ 4*q*loss (odds t) H W := by
  have hl' : 1 ≤ l := by
    by_contra! hh
    rw [show l = 0 by omega,pow_zero] at hl
    omega
  have hp := (mul_le_mul_of_nonneg_right (threshold_min hj hl') hq.le).trans ht
  have ht₀ : 0 < t := by linarith
  let k := min r (2^j)
  have hk : 1 ≤ k := le_min hr' Nat.one_le_two_pow
  have hK : k ≤ 2^j := min_le_right _ _
  have hR : ranked H W k :=
    fun E he => ⟨(hr E he).1,(hr E he).2.1,le_min (hr E he).2.2
      ((card_le_card (hr E he).2.1).trans hn)⟩
  have h₁ : (↑(2*j*l:ℕ):ℝ)*((↑(4*j:ℕ):ℝ)*(512*q))+t/2 ≤ t := by
    push_cast
    unfold threshold at ht
    linarith
  have hm := clock_budget hj (show k < 2^l from lt_of_le_of_lt (min_le_left _ _) hl)
  obtain ⟨G,hg,hc⟩ := induct hj hn hK (by positivity : 0 < t/2) hq.le
    (by linarith) le_rfl hm h₁ ht' hk hR
  have hb := budget_upper (show (k:ℝ) ≤ 2^j by exact_mod_cast hK) (one_le_pow₀ (by norm_num))
  have he := D_nn ht₀.le hr.base.empty_ok W
  refine ⟨G,hg,(mul_le_mul_of_nonneg_left hc ht₀.le).trans ?_⟩
  calc
    _ ≤ t * (2*(q/(t/2)) * D H W t ∅) := by gcongr
    _ = _ := by rw [start_loss hr.base ht₀.le];field_simp;ring

end Sprinkle

end
end Flagship.Containers.Routing
