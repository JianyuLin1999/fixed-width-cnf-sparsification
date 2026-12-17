import PrecisionTuning

/-!
# A tunable avoidance bound from a simultaneous assignment
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

theorem static_comparison (h : Static H W J b) (hb : 1 ≤ b)
    (hr : ranked H W r) (hR : r ≤ 2^k)
    (hx : 3 ≤ x) (hk : x ≤ k + (1:ℝ)) (hq : 0 < q)
    (hh : b * (4096*k*q) * x * (x+1) ≤ u) (hu' : u ≤ 1) :
    ∃ G, Covers G H ∧ u * bill q G ≤ ((x+1)/(x-1))^2 * q * loss (odds u) H W := by
  have hp : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hbb : 0 < b := by linarith
  have hk' : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have ha : 0 < 4096*k*q := by positivity
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hh
  obtain ⟨ht,hd⟩ := start_scale hu hu' hx hb ha hh
  have he : (x-1+1) * (u/x) = u := by field_simp; ring
  obtain ⟨G,hg,hh'⟩ := precision_price h hbb.le hk' hr hR hq (le_refl _) ht
    (by positivity) hd hm.le he
  have h₁ := mul_le_mul_of_nonneg_right (factor_floor hu hu' hx hk) (bill_pos hq.le G)
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hh')
    (show 0 ≤ x*(x+1)/(x-1)^2 by positivity)
  refine ⟨G,hg,?_⟩
  calc
    _ = x*(x+1)/(x-1)^2*(u*(x-1)^2/(x*(x+1))*bill q G) := by field_simp
    _ ≤ _ := h₂
    _ = _ := by field_simp

theorem static_probability (h : Static H W J b) (hb : 1 ≤ b)
    (hr : ranked H W r) (hR : r ≤ 2^k)
    (hx : 3 ≤ x) (hk : x ≤ k + (1:ℝ)) (hq : 0 < q)
    (hh : b * (4096*k*q) * x * (x+1) ≤ p) (hp' : p ≤ 1)
    (ht : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y / (((x+1)/(x-1))^2 * q))) := by
  have hm : 0 < x-1 := by linarith
  have hx' : 0 < x := by linarith
  have hbb : 0 < b := by linarith
  have hp : 0 ≤ p := le_trans (by positivity) hh
  have hr' : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨G,hg,hG⟩ := static_comparison h hb hr hR hx hk hq hh hp'
  apply (probability_bound hp hp' hr').trans
  rw [Real.exp_le_exp,neg_le_neg_iff,div_le_iff₀ (by positivity),mul_comm (loss _ _ _)]
  exact (mul_le_mul_of_nonneg_left (ht G hg) hp).trans hG



end
end Flagship.Containers.Routing
