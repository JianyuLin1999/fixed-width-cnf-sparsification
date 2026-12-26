import SplitFifthLevels

/-!
# The integer and one-fifth steps
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem OnGrid.fifth_choice (g : OnGrid w 5) (W : Finset V) (f : I → Finset V)
    (J P : Finset I) (a : ℕ) :
    extra W w f J P ≤ (a:ℝ)/5 ∨ ((a:ℝ)+1)/5 ≤ extra W w f J P :=
  g.fifth_skip a _

theorem fifth_single {A : ℝ} (hc : J.card ≤ 1) (hm : 1 ≤ m) (hA : 2/3 ≤ A) :
    (J.card:ℝ) ≤ (2:ℝ)^m*A := by
  have hp : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm
  have ht : (J.card:ℝ) ≤ 1 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ (2:ℝ)^m by positivity)]

/-- At integer budget three a cost of 9/5 leaves two rows of size at
most two. Rounding down 28/5 gives five labels. -/
theorem Family.fifth_nine (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m)
    (hu : left W w f T J ≤ m+0)
    (hx : extra W w f J P = 9/5) : (J.card:ℝ) ≤ (2:ℝ)^m*(2/3) := by
  rcases eq_or_lt_of_le hm with he|he
  · subst m
    norm_num at hu ⊢
    have ht := h.level_sum p hx.le hy hu (s:=6/5) (A:=2) (by linarith) (by
      intro R _ hr
      exact_mod_cast h.grid_two (J:=R) (by linarith))
    have hc : J.card < 6 := by exact_mod_cast (show (J.card:ℝ) < 6 by linarith)
    have hd : (J.card:ℝ) ≤ 5 := by exact_mod_cast (show J.card ≤ 5 by omega)
    linarith
  exact h.fifth_sum p hy prior hu 2 (9/5) (.lower (by omega))
    (by omega) hx.le (by push_cast;linarith) (by norm_num)

theorem Family.fifth_integer (h : Family W w f T) (g : OnGrid w 5)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m) :
    Level W w f T J m 0 (2/3) := by
  intro hu
  by_cases hc : 1 < J.card
  case neg => exact fifth_single (le_of_not_gt hc) (by omega) le_rfl
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  have cut := g.fifth_choice W f J P
  rcases cut 5 with hx|hx
  · exact h.fifth_sum p hy prior hu 1 1 (.integer (by omega)) (by omega)
      (by norm_num at hx;exact hx) (by push_cast;linarith [h.gain p.first]) (by norm_num)
  rcases cut 8 with h₈|h₈
  · exact h.fifth_sum p hy prior hu 2 (8/5) .upper (by omega)
      (by push_cast at h₈;exact h₈) (by push_cast at *;linarith) (by norm_num)
  rcases cut 9 with h₉|h₉
  · exact h.fifth_nine p hy prior hm hu (by push_cast at *;linarith)
  exact h.fifth_far p hy prior hu hm (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by push_cast at *;linarith)

theorem Family.fifth_lower (h : Family W w f T) (g : OnGrid w 5)
    (prior : FifthPrior W w f T J) (hm : 3 ≤ m) :
    Level W w f T J m (1/5) (3/4) := by
  intro hu
  by_cases hc : 1 < J.card
  case neg => exact fifth_single (le_of_not_gt hc) (by omega) (by norm_num)
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  have cut := g.fifth_choice W f J P
  rcases cut 5 with hx|hx
  · exact h.fifth_sum p hy prior hu 1 1 (.lower (by omega)) (by omega)
      (by norm_num at hx;exact hx) (by push_cast;linarith [h.gain p.first]) (by norm_num)
  rcases cut 6 with h₆|h₆
  · exact h.fifth_sum p hy prior hu 1 (6/5) (.integer (by omega)) (by omega)
      (by push_cast at h₆;exact h₆) (by push_cast at *;linarith) (by norm_num)
  rcases cut 10 with h₁|h₁
  · exact h.fifth_sum p hy prior hu 2 2 .upper (by omega)
      (by push_cast at *;linarith) (by push_cast at *;linarith) (by norm_num)
  exact h.fifth_far p hy prior hu hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by push_cast at *;linarith)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
