import ReuseLawBounds

/-!
# The exact leading multiplier at the transversal price
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem threshold (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (h : 4/3*Real.log (2*k:ℝ) ≤ m*p) :
    coin univ p (okay (test d k m)) ≤ Real.exp (-(p*m/4*Fintype.card (Word d))) := by
  have h₁ := (bounds hd hk hm (mul_nonneg (Nat.cast_nonneg m) hp)).2
  rw [mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0),coin_intensity] at h₁
  refine (compare_coin hp hp' univ (f:=okay (test d k m)) ?_).trans
    (h₁.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  · intro X Y hs
    by_cases hi : Legal (test d k m) Y
    · simp [okay,hi,hi.mono hs]
    simp only [okay,if_neg hi]; split <;> norm_num
  rw [mul_comm (p*m/4)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (rate_lower (by omega) (by positivity))
  push_cast
  linarith

theorem adjusted {β : ℝ} (hβ : β < 4/3) (l : ℕ) :
    ∃ (k m : ℕ) (t : ℝ), l ≤ k ∧ 2 ≤ k ∧ 8*k < m ∧ 0 < t ∧
    β * Real.log (2*k:ℝ) < m * chance (t/m) ∧
    rateCurve k t < m * chance (t/m) / 4 := by
  let a := (max β 1+4/3)/2
  have ha : β < a := by unfold a; linarith [le_max_left β (1:ℝ)]
  have ha' : a < 4/3 := by unfold a; linarith [max_lt hβ (by norm_num : (1:ℝ) < 4/3)]
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp (β*Real.log 2/(a-β)))
  obtain ⟨k,x,t,hk,hk',h₀,hx,ht,hc⟩ := large_rate ha' (max l L)
  obtain ⟨hl,h₁⟩ := max_le_iff.mp hk
  have hp : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have h₂ : 0 < Real.log ((↑(2*k):ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 2*k by omega))
  have hh := Real.log_lt_log (by positivity) (hL.trans_le (show (L:ℝ) ≤ k by exact_mod_cast h₁))
  rw [Real.log_exp,div_lt_iff₀ (sub_pos.mpr ha)] at hh
  have hb : β * Real.log (2*k:ℝ) < x*Real.log k := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    nlinarith
  let u := x*Real.log k/Real.log ((↑(2*k):ℝ))
  have hu : u*Real.log ((↑(2*k):ℝ)) = x*Real.log k := div_mul_cancel₀ _ h₂.ne'
  obtain ⟨m,hm,hp'⟩ := sample_large_row (r:=2*k) (by omega) (show 0 < u by unfold u; positivity)
    (hu.trans_lt ht)
  rw [hu] at hp'
  exact ⟨k,m,t,hl,hk',by omega,(mul_pos hx hp).trans ht,hb.trans hp',by linarith⟩

end
end Flagship.Containers.Routing.Reused.Hierarchy
