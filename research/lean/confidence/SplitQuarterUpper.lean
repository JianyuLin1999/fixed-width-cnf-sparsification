import SplitQuarterLower

/-!
# The three-quarter bound for separated families
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.quarter_near (h : Family W w f T)
    (p : Match f J P Q) (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : QuarterPrior W w f T J)
    (hx : extra W w f J P ≤ 5/4) (hu : left W w f T J ≤ m+3/4) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  by_cases he : J ⊆ P ∪ Q
  · simpa only [mul_one] using h.whole p
      (Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he)
      prior.high (by norm_num) hu
  obtain ⟨i,hi,hh⟩ := not_subset.mp he
  obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hh)
  have ht := h.advance p hi hip hiq prior.high (by norm_num) zero_le_one hy
    (m:=m) (k:=0) (by norm_num; linarith [h.gain p.first])
  rw [pow_zero,div_one,mul_one,factor_low (by linarith)] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem Family.quarter_upper (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (prior : QuarterPrior W w f T J)
    (hu : left W w f T J ≤ m+3/4) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  rcases m with _ | _ | _ | m
  · have ht := h.cut_base hs (by norm_num at hu;linarith)
    rw [pow_zero]
    exact_mod_cast ht
  · have ht := h.grid_two (by norm_num at hu;linarith : left W w f T J < 2)
    rw [pow_one]
    exact_mod_cast ht
  · have ht := h.quarter_five g hs (by norm_num at hu;linarith)
    norm_num
    exact_mod_cast ht
  generalize hm : m+1+1+1 = n at hu ⊢
  have hm' : 3 ≤ n := by omega
  by_cases hc : 1 < J.card
  case neg =>
    have ht : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
    exact ht.trans (one_le_pow₀ (by norm_num))
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  by_cases hx : extra W w f J P ≤ 5/4
  · exact h.quarter_near p hy prior hx hu
  by_cases hz : 2 ≤ extra W w f J P
  · rcases le_total 3 (extra W w f J P) with hh|hh
    · exact h.far p hy hu (by norm_num) (by norm_num) (by linarith)
    linarith [h.level_high p hh hy prior hu (m:=n) (by linarith)]
  have hx' : extra W w f J P = 3/2 ∨ extra W w f J P = 7/4 := by
    unfold extra at hx hz ⊢
    rcases g.quarter_cases _ (h.gain p.first) with hh|hh|hh|hh|hh|hh <;>
      first | exact Or.inl hh | exact Or.inr hh | exfalso;linarith
  have h₁ : 1 ≤ n := by omega
  have hp : (2:ℝ)^n = 2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel h₁]
  rcases hx' with he|he
  · have hl := h.level_sum p he.le hy hu (A:=(2:ℝ)^(n-1)*(3/4))
      (s:=(n:ℝ)-1+1/4) (by linarith) (by
        exact fun _ hr hR => prior.low _ hr.sub _ (by omega)
          (by rw [Nat.cast_sub h₁];push_cast;linarith))
    rw [hp]
    linarith [show 0 ≤ (2:ℝ)^(n-1) by positivity]
  have ha := h.level_row prior (m:=n) (by omega) p.first
    (by linarith [left_drop (T:=T) (w:=w) (W:=W) p.first le_rfl])
  have hb := h.level_row prior (m:=n) (by omega) p.second
    (by linarith [left_drop (T:=T) p.second hy])
  have hn := h.sides p
  rw [he] at hn
  linarith [show 0 ≤ (2:ℝ)^n by positivity]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
