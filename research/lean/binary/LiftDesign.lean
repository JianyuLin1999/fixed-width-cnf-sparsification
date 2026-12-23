import LiftPrices
import BinaryCalibration

/-!
# Witness-resistant designs at every sufficiently large mesh point
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

theorem designs (hk : 5 ≤ K) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ l : ℕ in atTop, ∃ Y : Alphabet ((l^4)^(K+2)) (((l^4)^K)^2),
      Prices Y (spreadPrice (l^4) K) (Real.exp (1/(l:ℝ))) δ := by
  have ht : Tendsto (fun l : ℕ => l^4) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [tiny_hits (by omega : 0 < K),ht.eventually (slack hk),
    pattern_bound K,eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((4*(K:ℝ)+7)/δ))]
    with l hY hs ht hl hc
  obtain ⟨Y,hy⟩ := hY
  have hn : 2 ≤ l^4 := (by omega : 2 ≤ l).trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < l) (by decide : 1 ≤ 4))
  have hh : 2 ≤ (l^4)^(K+2) := hn.trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < l^4) (by omega : 1 ≤ K+2))
  have hq := single_bit K hl
  have hr := relative_loss hd hc (by omega : 2 ≤ l)
  have hl' : 0 < l := by omega
  refine ⟨Y,hh,by positivity,spread_price hk hn,Real.one_le_exp_iff.mpr (by positivity),
    hy.full ?_,_,_,K,_,(l^4)^K*l^4+1,_,hy,hy.close_le,?_,by positivity,ht,hq.1,hq.2,?_⟩
  · have hbound : ((l:ℝ)^4)^K * (l:ℝ)^4 + 1 < ((l:ℝ)^4)^(K+2) := by
      have hh' := mul_lt_mul_of_pos_right hu (by positivity : 0 < ((l:ℝ)^4)^(K+2))
      have h₁ : 0 ≤ 2*((2*(K:ℝ)+2)*(1/(l:ℝ)^3*((l:ℝ)^4)^(K+2))) := by positivity
      have h₂ : 0 ≤ (l:ℝ)^2*(1/(l:ℝ)^3*((l:ℝ)^4)^(K+2)) := by positivity
      linarith only [h₁,h₂,hr,hh']
    exact_mod_cast hbound
  · exact fun hf hw hi => few_implications hf hw hi hy hs (by positivity)
  push_cast
  linarith only [hr]

theorem fractional_price (he : 0 < ε) (hk : 0 < k) (hl : 0 < l)
    (hh : ε⁻¹ ≤ (l:ℝ)^k) : 1/(l:ℝ) ≤ ε^((k:ℝ)⁻¹) := by
  have hi := (inv_le_inv₀ (by positivity) (by positivity)).mpr hh
  rw [inv_inv,← inv_pow] at hi
  have ht := Real.rpow_le_rpow (by positivity) hi (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ (by positivity),Real.rpow_one] at ht
  simpa using ht

end
end Flagship.Binary.Lift
