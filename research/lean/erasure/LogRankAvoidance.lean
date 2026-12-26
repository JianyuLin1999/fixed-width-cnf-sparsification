import LogRankPrice

/-!
# Logarithmic avoidance with an unrestricted price
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem avg_one (W : Finset V) (f : Finset V → ℝ) : avg W 1 f = f W := by
  classical
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i W hi ih => rw [avg_insert hi,ih,ih]; ring

theorem coin_full (hb : Based H W) (hp : 0 < x) (hx : Heavy q x H) :
    coin W 1 (okay H) = 0 := by
  obtain ⟨E,he⟩ := hx.has hp
  have hn : ¬Legal H W := fun h => h E he (hb _ he).2
  exact (avg_one W (okay H)).trans (if_neg hn)

theorem coin_le_one (H : Graph V) (W : Finset V) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    coin W p (okay H) ≤ 1 := by
  refine avg_mono (f:=okay H) (W:=W) hp hp' ?_
  intro X _
  unfold okay
  split <;> norm_num

theorem avoidance (hr : ranked H W r) (hq : 0 < q)
    (hl : scale r*q ≤ p) (hp : p ≤ 1) (hx : Heavy q x H) :
    coin W p (okay H) ≤ exp (-(p*x/(3*q))) := by
  classical
  have h₀ := (mul_pos (scale_pos r) hq).trans_le hl
  rcases le_or_gt x 0 with h|h
  · exact (coin_le_one _ _ h₀.le hp).trans (one_le_exp_iff.mpr
      (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos h₀.le h) (by positivity))))
  rcases hp.eq_or_lt with he|he
  · subst p
    rw [coin_full hr.base h hx]
    exact (exp_pos _).le
  have hu := mass_pos (independent_ideal hr.base) h₀ he
  rw [independent_mass] at hu
  rw [←log_le_iff_le_exp hu,le_neg,div_le_iff₀ (by positivity),mul_comm _ (3*q)]
  exact price hr hq hl he hx

theorem density (hr : ranked H W r) (hq : 0 < q)
    (hl : scale r*q ≤ p) (hp : p ≤ 1)
    (hx : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ exp (-(δ*p*W.card)) := by
  have h₀ := (mul_pos (scale_pos r) hq).trans_le hl
  rcases le_or_gt δ 0 with hd|hd
  · exact (coin_le_one _ _ h₀.le hp).trans (one_le_exp_iff.mpr (neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd h₀.le)
        (by positivity))))
  refine (avoidance hr hq hl hp hx).trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ p*δ*q*W.card by positivity]

end
end Flagship.Containers.Routing.Erasure
