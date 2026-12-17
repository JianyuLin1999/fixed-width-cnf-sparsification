import Trials

/-!
# Concentration at the binomial scale

The target mean may slightly overestimate the actual one. This absorbs
the unavailable vertices in a partial clique without any conditioning.
-/
namespace Typical.Trials
open Finset Signal
open scoped Classical
noncomputable section
variable {E I : Type*} [Fintype E] [DecidableEq E]
variable {d : ℕ} {s : Finset I} {U : I → Finset E} {h μ : ℝ}

def Around (h μ x : ℝ) : Prop := (1-h)*μ ≤ x ∧ x ≤ (1+h)*μ

theorem concentration (hu : ∀ i ∈ s, (U i).card = d)
    (hp : (↑s : Set I).PairwiseDisjoint U) (hh : 0 < h) (hh' : h ≤ 1) (hm : 0 ≤ μ)
    (hl : (1-h/2)*μ ≤ (s.card:ℝ)/2^d) (hr : (s.card:ℝ)/2^d ≤ μ) :
    prob (univ.filter fun H => ¬ Around h μ (successes s U H).card) ≤
      2 * Real.exp (-(h^2 * μ)/16) := by
  let X := fun H => ((successes s U H).card:ℝ)
  let A := univ.filter fun H => X H < (1-h)*μ
  let B := univ.filter fun H => (1+h)*μ < X H
  have ha : prob A ≤ Real.exp (-(h^2 * μ)/16) := by
    have ht : |-(h/4)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply (exp_markov hu hp ht A (u := -(h/4)*((1-h)*μ)) (fun H hH =>
      mul_le_mul_of_nonpos_left (mem_filter.mp hH).2.le (by linarith))).trans
    apply Real.exp_le_exp.mpr
    have hn : -(h/4) + (-(h/4))^2 ≤ 0 := by nlinarith
    linarith [mul_le_mul_of_nonpos_left hl hn,show 0 ≤ h^3*μ by positivity]
  have hb : prob B ≤ Real.exp (-(h^2 * μ)/16) := by
    have ht : |h/4| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply (exp_markov hu hp ht B (u := h/4*((1+h)*μ)) (fun H hH =>
      mul_le_mul_of_nonneg_left (mem_filter.mp hH).2.le (by positivity))).trans
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ h/4 + (h/4)^2 by positivity),
      show 0 ≤ h^2*μ by positivity]
  rw [two_mul]
  refine le_trans (prob_mono ?_) ((prob_union A B).trans (add_le_add ha hb))
  intro H hH
  simp only [A,B,mem_union,mem_filter,mem_univ,true_and,X]
  exact or_iff_not_imp_left.mpr fun h₁ => lt_of_not_ge
    fun h₂ => (mem_filter.mp hH).2 ⟨not_lt.mp h₁,h₂⟩

theorem singletons (R : Finset E) {t θ : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hθ : t ≤ θ) :
    prob (univ.filter fun H : Finset E =>
      ¬ ((H ∩ R).card:ℝ) ≤ (R.card:ℝ)/2 + θ*Fintype.card E) ≤
      Real.exp (-(t^2 * Fintype.card E)/2) := by
  let F := fun e : E => ({e}:Finset E)
  have hp : (↑R : Set E).PairwiseDisjoint F := by
    intro i _ j _ h
    simpa [F] using h
  have hi (H : Finset E) : successes R F H = H ∩ R := by
    ext e
    simp [successes,F,and_comm]
  have hb := exp_markov (s:=R) (d:=1) (fun i _ => card_singleton i) hp
    (abs_le.mpr ⟨by linarith,ht'⟩) (univ.filter fun H : Finset E =>
      ¬ ((H ∩ R).card:ℝ) ≤ (R.card:ℝ)/2 + θ*Fintype.card E)
    (u := t*((R.card:ℝ)/2 + θ*Fintype.card E)) (by
      intro H hH
      rw [hi]
      exact mul_le_mul_of_nonneg_left (not_le.mp (mem_filter.mp hH).2).le ht.le)
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  rw [pow_one]
  have hr : (R.card:ℝ) ≤ Fintype.card E := Nat.cast_le.mpr (card_le_univ _)
  linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg t),
    mul_le_mul_of_nonneg_left hθ (show 0 ≤ t*Fintype.card E by positivity)]

end
end Typical.Trials
