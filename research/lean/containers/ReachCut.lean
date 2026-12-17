import ReachLong

/-!
# Truncation of all long edges at no logarithmic cost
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


namespace Reach



def scale (j l : ℕ) : ℝ := 32768 * (j:ℝ)^2 * l

theorem scale_min (hj : 10 ≤ j) (hl : 1 ≤ l) : 65536 ≤ scale j l := by
  have h₁ : 10 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  exact (show (65536:ℝ) ≤ 32768*j^2 by nlinarith).trans
    (le_mul_of_one_le_right (by positivity) h₂)

theorem short (hj : 10 ≤ j) (hn : Near H L) (hr : ranked H W k)
    (hk : 1 ≤ k) (hK : k ≤ 2^j) (hl : k < 2^l)
    (hq : 0 < q) (ht : scale j l * q ≤ t) (ht' : t ≤ 1)
    (htb : t ≤ 2^j*q) (hv : 64*(L*t) ≤ 2^j) :
    ∃ G, Covers G H ∧ t * bill q G ≤ 3*q*D H W t ∅ := by
  have hl' : 1 ≤ l := by
    by_contra! hh
    rw [show l = 0 by omega,pow_zero] at hl
    omega
  have hp := (mul_le_mul_of_nonneg_right (scale_min hj hl') hq.le).trans ht
  have ht₀ : 0 < t := by linarith
  have h₁ : (↑(2*j*l:ℕ):ℝ)*(2*((↑(4*j:ℕ):ℝ)*(512*q)))+3*t/4 ≤ t := by
    push_cast
    unfold scale at ht
    linarith
  have h₂ : t ≤ 2^j*((↑(4*j:ℕ):ℝ)*(512*q)) := by
    refine htb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h' : 1 ≤ (↑(4*j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 4*j by omega)
    exact (show q ≤ 512*q by linarith).trans (le_mul_of_one_le_left (by positivity) h')
  have hZ : (1024:ℝ) ≤ 2^j :=
    (show (1024:ℝ) ≤ 2^10 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hm := clock_budget (show 4 ≤ j by omega) hl
  obtain ⟨G,hg,hc⟩ := induct (by omega) hZ hK (by positivity : 0 < 3*t/4) hq.le
    (by linarith) le_rfl hm h₁ ht' h₂ hv hn hk hr
  have hb := budget_upper (show (k:ℝ) ≤ 2^j by exact_mod_cast hK) (one_le_pow₀ (by norm_num))
  have he := D_nn ht₀.le hr.base.empty_ok W
  refine ⟨G,hg,(mul_le_mul_of_nonneg_left hc ht₀.le).trans ?_⟩
  calc
    _ ≤ t * (2*(q/(3*t/4)) * D H W t ∅) := by gcongr
    _ = 8/3*q*D H W t ∅ := by field_simp;ring
    _ ≤ _ := by gcongr;norm_num

theorem sub_loss (ha : A ⊆ H) (ht : 0 ≤ t) (hb : Based H W) :
    D A W t ∅ ≤ D H W t ∅ := by
  rw [D,D,neg_le_neg_iff]
  refine Real.log_le_log (Z_pos ht hb.empty_ok W) (law_mono ht fun Y _ => ?_)
  by_cases h : Legal H (∅ ∪ Y)
  · have h' : Legal A (∅ ∪ Y) := fun E he => h E (ha he)
    simp only [okay,if_pos h,if_pos h',le_refl]
  simp only [okay,if_neg h]
  split <;> norm_num


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
