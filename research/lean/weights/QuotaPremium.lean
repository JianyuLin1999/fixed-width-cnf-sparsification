import QuotaEvent

/-!
# Pricing the first level at the cost of all singletons
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def strength (p q L : ℝ) := (1-1/(2*L))*(p/q)

theorem strength_pos (hL : 1 ≤ L) (hp : 0 < p) (hq : 0 < q) : 0 < strength p q L := by
  exact mul_pos (sub_pos.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith))) (by positivity)

theorem base_rate (hL : 1 ≤ L) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    strength p q L * (q*n + (q*n)/(16*L)) ≤ (1-1/(3*L))*(p*n) := by
  have hl : 0 < L := by linarith
  have he : (1-1/(2*L))*(1+1/(16*L)) ≤ 1-1/(3*L) := by
    field_simp;linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [strength];field_simp;exact le_rfl

omit [DecidableEq V] in
theorem first (hL : 1 ≤ L) (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q)
    (hk : 1024*L^3*q ≤ p) (W : Finset V) :
    miss W p (cutAt L q W.card) ≤ Real.exp
      (-(strength p q L*(q*W.card + upper q W.card (cutAt L q W.card + 1)))) := by
  have hl : 0 < L := by linarith
  let k := ⌊64*L*(q*W.card)⌋₊
  have hh : (k:ℝ) ≤ 64*L*(q*W.card) := Nat.floor_le (by positivity)
  have hx : Real.log (16*L) ≤ 3*L := by
    rw [Real.log_mul (by norm_num) hl.ne',show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos hl]
  have hd : k*Real.log (16*L) ≤ 3/(16*L)*(p*W.card) := by
    refine le_trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) ?_
    apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) W.card)]
  have h₂ : (W.card:ℝ)*(odds p/(16*L)) ≤ 7/(64*L)*(p*W.card) := by
    field_simp;linarith [mul_le_mul_of_nonneg_right (gentle hp.le hu) (Nat.cast_nonneg (α:=ℝ) W.card)]
  have hf := mul_le_mul_of_nonneg_left (add_le_add_right (large_price hL hq W.card) (q*W.card))
    (strength_pos hL hp hq).le
  apply le_trans (markov hp.le (by linarith : 1 ≤ 16*L) k W)
  apply Real.exp_le_exp.mpr
  have ht : 3/(16*L) + 7/(64*L) ≤ 1/(3*L) := by field_simp;linarith
  linarith [hf.trans (base_rate hL hp hq W.card),
    mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ p*W.card)]

end
end Flagship.Containers.Routing.Profile
