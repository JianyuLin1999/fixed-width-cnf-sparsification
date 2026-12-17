import SwitchAverage

/-!
# Accounting for both errors in the induction on rank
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

def budget (k : ℕ) (z : ℝ) := 3/2 - (1/2:ℝ)^k + (k:ℝ)/(4*z)

theorem budget_lower (hk : 1 ≤ k) (hz : 1 ≤ z) : 1 ≤ budget k z := by
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  unfold budget
  have he : 0 < z := by linarith
  linarith [show 0 ≤ (k:ℝ)/(4*z) by positivity]

theorem budget_upper (hk : (k:ℝ) ≤ z) (hz : 1 ≤ z) : budget k z ≤ 2 := by
  have hp : 0 < z := by linarith
  have hh : (k:ℝ)/(4*z) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold budget
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^k by positivity]

theorem budget_step (hk : (k:ℝ) ≤ z) (hz : 1 ≤ z) (hs : s < k) :
    (1/2:ℝ)^k + budget s z * (1+1/(8*z)) ≤ budget k z := by
  have hp : 0 < z := by linarith
  have h₁ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (hs : s+1 ≤ k)
  rw [pow_succ] at h₁
  have h₂ : (s:ℝ)+1 ≤ k := by exact_mod_cast hs
  have h₃ := budget_upper (show (s:ℝ) ≤ z by linarith) hz
  have h₄ : budget s z * (1/(8*z)) ≤ 1/(4*z) :=
    (mul_le_mul_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ 1/(8*z))).trans_eq (by ring)
  have h₅ := div_le_div_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ 4*z)
  rw [mul_add,mul_one]
  refine (add_le_add le_rfl (add_le_add le_rfl h₄)).trans ?_
  unfold budget
  rw [add_div] at h₅
  linarith

theorem easy (ht : 0 < t) (hu : u ≤ t) (hu' : 0 < u) (hq : 0 ≤ q)
    (hz : 1 ≤ z) (hk : 1 ≤ k) (hr : ranked H W 1) :
    ∃ G, Covers G H ∧ bill q G ≤ budget k z * (q/u) * D H W t ∅ := by
  refine ⟨H,own_cover fun E he => (hr E he).1,(rank_one ht hr hq).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left hq hu' hu).trans
    (le_mul_of_one_le_left (by positivity) (budget_lower hk hz))) (D_nn ht.le hr.base.empty_ok W)

end Sprinkle

end
end Flagship.Containers.Routing
