import TraceHazard

/-!
# Sharp exponential survival for protected lists in any uniform sample
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem trace_induction (hn : 0 < n) (ha : Uniform A j) (hne : A.Nonempty) (hf : Ranked h F)
    (ht : TraceTest A F h j d) (hd : 0 ≤ d) (hl : relative h j (tick F j) ≤ 1/2)
    (hx : x = slacken h j (tick F j)) (hi : i ≤ j) :
    Tracked A F h j i x d ∧ Real.exp (-(x^(h+1)*tick F i)) ≤ tracked A F h j i d := by
  have hh : 0 ≤ relative h j (tick F j) := by
    have h₀ : 0 ≤ tick F j := toll_nn (by positivity) _
    unfold relative
    positivity
  have hx' : 1 ≤ x := by unfold slacken at hx; linarith
  have hx'' : x ≤ 2 := by unfold slacken at hx; linarith
  induction i with
  | zero =>
    refine ⟨tracked_zero _ _ hne hd _ _,?_⟩
    rw [tick_zero hf,tracked,law_empty hne,val,flag_yes hf.empty]
    simp
  | succ i ih =>
    obtain ⟨hc,he⟩ := ih (by omega)
    have h₁ := hc.hazard ha hi hn hf ht hx' hd
    have h₂ := rate_control hn hi hf hx' hx''
    have hp := zero_lt_one.trans_le hx'
    obtain ⟨hr,hs⟩ := loss_rules hh hl
      (mul_nonneg (pow_nonneg hp.le h) (tick_growth F i)) h₂ hx
    have hy := tracked_nn A F h j i hd
    refine ⟨hc.next ha hi hn ht hx' hd ?_,?_⟩
    · exact (le_mul_of_one_le_left hy hr).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₁ hp.le)
    have he' : -(x^(h+1)*tick F (i+1)) =
        -(x*(x^h*changeAt F i)) + -(x^(h+1)*tick F i) := by
      rw [changeAt,pow_succ]
      ring
    rw [he',Real.exp_add]
    exact (mul_le_mul hs he (Real.exp_pos _).le ((Real.exp_pos _).le.trans hs)).trans h₁

theorem protected_price (hn : 0 < n) (ha : Uniform A j) (hf : Ranked h F)
    (ht : TraceTest A F h j d) (hd : 0 ≤ d) (hl : relative h j (tick F j) ≤ 1/2) :
    (Real.exp (-(slacken h j (tick F j)^(h+1)*tick F j)) - j*leakage h j d)*A.card ≤
        ((avoids A F).card:ℝ) := by
  by_cases h : A.Nonempty
  · have hh := (trace_induction hn ha h hf ht hd hl rfl (le_refl j)).2
    rw [tracked,law_full ha,←sub_le_iff_le_add,avg] at hh
    unfold val at hh
    simpa only [flag_sum] using! (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))).mp hh
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [avoids]

end
end Typical.Survival
