import BinaryRetention
import LargeAlphabet

/-!
# Designs with logarithmic price asymptotic to the logarithm of block size
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


theorem designs (hK : 5 ≤ K) (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ Y : Alphabet (N^(K+2)) ((N^K)^2),
      Design Y (spreadPrice N K) δ := by
  let ρ := δ / (4*(2*(K:ℝ)+1))
  have hr : 0 < ρ := by unfold ρ; positivity
  filter_upwards [alphabet_exists (show 0 < K by omega) hr,slack hK,
    eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4/δ))] with N hY hs hn hN
  obtain ⟨Y,hy⟩ := hY
  have h0 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (1:ℝ) ≤ N := by linarith
  have hn1 : (0:ℝ) < N := by linarith
  have hhh : 2 ≤ N^(K+2) :=
    hn.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < N) (by omega : 1 ≤ K+2))
  have hsz : (N:ℝ)^K * N + 1 ≤ δ * (N:ℝ)^(K+2) / 2 := by
    rw [pow_add]
    have hl : 4 ≤ (N:ℝ)*δ := (div_le_iff₀ hd).mp hN
    have ha : 1 ≤ (N:ℝ)^K * N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn0) hn0
    linarith only [ha,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (N:ℝ)^K*N)]
  have hsmall : (N:ℝ)^K*N+1 < (N:ℝ)^(K+2) :=
    hsz.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hd' (show 0 < (N:ℝ)^(K+2) by positivity)])
  refine ⟨Y,hhh,by positivity,spread_price hK hn,N,N^K,K,ρ,hy,hs,
    by positivity,by exact_mod_cast hsmall,?_⟩
  push_cast
  have he : (2*(K:ℝ)+1) * ρ = δ/4 := by unfold ρ; field_simp
  rw [← mul_assoc (2*(K:ℝ)+1),he]
  linarith only [hsz]

theorem price_log (hN : 0 < N) : Real.log (spreadPrice N K) = ((K:ℝ)-5)*Real.log N := by
  rw [spreadPrice,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  ring

end
end Flagship.Binary
