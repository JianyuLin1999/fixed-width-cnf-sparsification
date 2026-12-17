import LetterProjection

/-!
# The numerical inequalities used by the local and external tests
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


/-- An error budget measured as a fraction of the chosen section. -/
structure Slack (h M N a T : ℕ) (q : ℝ) : Prop where
  nn : 0 ≤ q
  two : 2*q*a < 1
  local_fee : q*(4*h + h*N) < 1
  reuse : q*(4*h + a) < 1
  fan : q*(4*h*T) + M * (q*(N*q) + q*(a*q)^T) < 1

def spreadPrice (N K : ℕ) : ℝ := (N:ℝ)^K / (N:ℝ)^5

theorem spread_price (hk : 5 ≤ K) (hn : 2 ≤ N) : 1 ≤ spreadPrice N K := by
  unfold spreadPrice
  have hh : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  rw [le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ hh hk

theorem slack (hk : 5 ≤ K) :
    ∀ᶠ N : ℕ in atTop, Slack (N^(K+2)) ((N^K)^2) N (N^K) K
      (spreadPrice N K / (↑((N^K)^2) : ℝ)) := by
  filter_upwards [eventually_ge_atTop (16*K+16)] with N hn
  have hn' : 16*(K:ℝ)+16 ≤ N := by exact_mod_cast hn
  have hh : 1 ≤ (N:ℝ) := by linarith
  have hp : 0 < (N:ℝ) := by linarith
  have hpow (r : ℕ) (hr : 1 ≤ r) : (N:ℝ) ≤ (N:ℝ)^r := by
    simpa using pow_le_pow_right₀ hh hr
  constructor <;> unfold spreadPrice <;> push_cast <;> try positivity
  · field_simp
    linarith [hpow 5 (by decide)]
  · rw [pow_add]; field_simp
    nlinarith [hpow 2 (by decide)]
  · rw [pow_add]; field_simp
    nlinarith [hpow 3 (by decide)]
  rw [pow_add]
  have he : (N:ℝ)^K * (N^K / (N:ℝ)^5 / (N^K)^2) = (1/N^5) := by field_simp
  rw [he, div_pow,one_pow,← pow_mul]
  have ht : (N:ℝ)^K ≤ (N:ℝ)^(5*K) := pow_le_pow_right₀ hh (by omega)
  have hs : (N:ℝ)^K / (N:ℝ)^(5*K) ≤ 1 := div_le_one_of_le₀ ht (by positivity)
  have ha : 4*(K:ℝ)/(N:ℝ)^3 + (1/(N:ℝ)^9 + 1/(N:ℝ)^5) < 1 := by
    have hh' (r : ℕ) (hr : 1 ≤ r) : 1/(N:ℝ)^r ≤ 1/N :=
      one_div_le_one_div_of_le hp (hpow r hr)
    have hl := mul_le_mul_of_nonneg_left (hh' 3 (by decide)) (show 0 ≤ 4*(K:ℝ) by positivity)
    have hu : (4*(K:ℝ)+2) * (1/N) < 1 := by field_simp; linarith
    simp only [div_eq_mul_one_div (4*(K:ℝ))]
    linarith only [hl,hu,hh' 5 (by decide),hh' 9 (by decide)]
  refine lt_of_le_of_lt ?_ ha
  have ht' : (N:ℝ)^K ≤ ((N:ℝ)^5)^K := by rwa [← pow_mul]
  field_simp
  have hv := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (N:ℝ)^4*((N:ℝ)^K)^2 by positivity)
  simp only [pow_mul (N:ℝ) K 2]
  linarith only [hv]

end
end Flagship.Binary
