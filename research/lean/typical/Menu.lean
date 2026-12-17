import BoundedPieces

/-!
# Selecting different syntactic budgets after observing the input

A joint dictionary has only a negligible cost for naming a triple of
polynomially bounded integers. The selected triples may differ from
one piece to the next. There is no independence assumption.
-/
namespace Typical.Budget
open Filter Finset Signal Induced
open scoped Classical Topology
noncomputable section
variable {n k : ℕ} {ε d : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

abbrev Label := ℕ × ℕ × ℕ

def choices (n k : ℕ) : Finset Label :=
  let R := range (n^k + 1)
  R ×ˢ R ×ˢ R

theorem chosen {i j l : ℕ} :
    (i,j,l) ∈ choices n k ↔ i ≤ n^k ∧ j ≤ n^k ∧ l ≤ n^k := by
  simp [choices]

theorem names (hk : 2 ≤ k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((choices n k).card:ℝ) ≤ Real.exp (ε*n.choose k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  filter_upwards [metadata_small hk (show 0 < ε/(3*(k+1:ℝ)) by positivity),
    eventually_ge_atTop 1] with n hm hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have h₁ : (n:ℝ)^k+1 ≤ Real.exp (((k:ℝ)+1)*n) := by
    have hb : (n:ℝ)^k+1 ≤ 2*(n:ℝ)^k := by linarith only [one_le_pow₀ (n:=k) hn']
    apply hb.trans
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    linarith only [Real.log_two_lt_d9,hn',
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn₀) hk'.le,hk']
  simp only [choices,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  refine (mul_le_mul h₁ (mul_le_mul h₁ h₁ (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [div_mul_eq_mul_div] at hm
  linarith only [(le_div_iff₀ (by positivity)).mp hm]

def menu (n k : ℕ) (D : Label → Dictionary n) :=
  (choices n k).biUnion D

theorem pay (D : Label → Dictionary n) {L : ℝ}
    (h : ∀ s ∈ choices n k, ((D s).card:ℝ) ≤ Real.exp L) :
    ((menu n k D).card:ℝ) ≤ (choices n k).card * Real.exp L := by
  refine (Nat.cast_le.mpr (card_biUnion_le (s:=choices n k) (t:=D))).trans ?_
  rw [Nat.cast_sum]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]

theorem collective (hk : 2 ≤ k) (h : Profile.Lower k M err d)
    (he : 0 < ε) (D : ∀ n, Label → Dictionary n)
    (hb : ∀ᶠ n in atTop, ∀ s ∈ choices n k,
      ((D n s).card:ℝ) ≤ Real.exp ((d-2*ε)*n.choose k*Real.log 2)) :
    Tendsto (fun n => prob (successes (edges n k) (menu n k (D n)) (M n) (err n)))
      atTop (𝓝 0) := by
  apply h ε he
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [hb,names hk (show 0 < ε*Real.log 2 by positivity)] with n ht hn
  refine (pay (D n) ht).trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  rw [← Real.exp_add,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
  exact le_of_eq (by ring)

end
end Typical.Budget
