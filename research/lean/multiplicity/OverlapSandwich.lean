import OverlapEntropy

/-!
# Polynomial factors uniform in the clause saving
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}
open Filter Topology

theorem log_base (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    Real.log (base t b s) / t = rate b (s/(t:ℝ)) := by
  have ht' : (0:ℝ) < t := by positivity
  have hb' : (0:ℝ) < b := by positivity
  unfold base
  split
  next h =>
    rw [rate_low hb ((div_le_div_iff₀ ht' hb').mpr (by exact_mod_cast h)),Real.log_one,zero_div]
  next h =>
    have hr : 2*t ≤ s*b := by omega
    have h₀ : (2:ℝ)/b ≤ (s:ℝ)/t :=
      (div_le_div_iff₀ hb' ht').mpr (by exact_mod_cast hr)
    have hn := (scale_pos hb ht hs hr).ne'
    unfold scale at hn ⊢
    rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      Real.log_pow,Real.log_pow,Nat.cast_sub hs,rate,max_eq_right h₀]
    unfold unitCost pairCost entropy part
    field_simp
    ring

theorem price_min (hb : 2 < b) (hs : s ≤ t) :
    base t b s ≤ optimum t b s ∧
      ∀ L ∈ prices t b s, optimum t b s ≤ L := by
  have h₀ : BddBelow (prices t b s) := ⟨1,fun _ h => at_least_one h⟩
  refine ⟨le_csInf ⟨_,upper hb hs⟩ ?_,fun _ h => csInf_le h₀ h⟩
  intro L h
  unfold base
  split
  · exact at_least_one h
  have ht : 0 < t := by
    by_contra! ht
    have he : s = 0 := by omega
    subst s
    simp_all
  exact (tradeoff hb ht hs (by omega)).1 _ h

theorem inflated (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    1 ≤ ((t:ℝ)+1)*scale t b s := by
  have h : (sphere t b s:ℝ) ≤ (b:ℝ)^t := by exact_mod_cast sphere_le hb s t
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < sphere t b s by exact_mod_cast sphere_pos hb hs)
  rw [one_mul]
  exact h.trans (inverse_fraction hb ht hs)

theorem sandwich (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    base t b s ≤ optimum t b s ∧ optimum t b s ≤ 4*(b+2)*(t:ℝ)^2 * base t b s := by
  obtain ⟨hl,hu⟩ := price_min hb hs
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨hl,?_⟩
  unfold base
  split
  next hr =>
    refine (hu _ (low_saving hb.le hr)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) ht') (Nat.cast_nonneg (α:=ℝ) b)]
  next hr =>
    have hg := le_of_not_ge hr
    have h₀ : ((t:ℝ)*b+2)*(t+1) ≤ 4*(b+2)*(t:ℝ)^2 := by
      have h₁ : (t:ℝ)*b+2 ≤ (b+2)*(t:ℝ) := by linarith
      have h₂ : (t:ℝ)+1 ≤ 4*t := by linarith
      nlinarith only [mul_le_mul h₁ h₂ (by positivity) (by positivity)]
    refine (hu _ (upper hb hs)).trans ((row_count hb ht hs).trans ?_)
    have he := mul_le_mul_of_nonneg_right h₀ (scale_nn hb ht hs hg)
    linarith only [he,inflated hb ht hs]

end
end Flagship.Binary.Multiplicity
