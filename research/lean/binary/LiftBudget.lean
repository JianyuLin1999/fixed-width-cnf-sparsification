import LiftCurve
import PrintedLimits

/-!
# Converting the fractional bit charge to an auxiliary density allowance
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ γ : ℝ}

/-- Auxiliary bits need not be at most a constant multiple of the cover rate. -/
def Subpower (γ : ℝ → ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ γ ε) ∧
  ∀ σ : ℝ, 0 < σ → ∀ᶠ ε in 𝓝[>] (0:ℝ), γ ε ≤ ε^(1-σ)

theorem saving (ha : 0 < α) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ γ : ℝ, γ ≤ ε^(1-α/512) →
      ε*Real.log 2 + ε^(α/256)*γ < ((1+α/8)*ε)*Real.log 2 := by
  have hc : 0 < α/8*Real.log 2 := by have := ltwo; positivity
  have ht : Tendsto (fun ε : ℝ => ε^(α/512)) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < α/512 := by positivity
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const (x := (0:ℝ)) (q := α/512)
        (Or.inr hp.le)).continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  filter_upwards [ht.eventually_lt_const hc,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)]
    with ε he hε
  intro γ hγ
  have hp := hε.1
  have hi := mul_le_mul_of_nonneg_left hγ (by positivity : 0 ≤ ε^(α/256))
  rw [← Real.rpow_add hp,show α/256+(1-α/512) = 1+α/512 by ring,
    Real.rpow_add hp,Real.rpow_one] at hi
  linarith only [hi,mul_lt_mul_of_pos_left he hp]

theorem cap (hz : 0 ≤ ζ) (hb : ∀ i, (a₀ i:ℝ) ≤ γ*n) :
    paid a₀ ζ ≤ (l:ℝ)*Real.exp (ζ*γ*n) := by
  rw [paid,show (l:ℝ)*Real.exp (ζ*γ*n) = ∑ _i : Fin l, Real.exp (ζ*γ*n) by simp]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb i) hz)

theorem pay {P : ℕ → ℝ} (hp : PolyBound P) (hy : 0 < y)
    (hg : ε*Real.log 2 + ζ*γ < R*Real.log 2) :
    ∀ᶠ n : ℕ in atTop, P n * (2:ℝ)^(ε*n) * Real.exp (ζ*γ*n) < y * (2:ℝ)^(R*n) := by
  obtain ⟨A,d,_,ha⟩ := hp
  have ht := (slow d (sub_pos.mpr hg)).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ha,ht.eventually_lt_const hy] with n hn hl
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_assoc,← Real.exp_add,← div_lt_iff₀ (by positivity),mul_div_assoc,← Real.exp_sub]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
  convert hl using 1
  rw [show Real.log 2*(ε*n)+ζ*γ*n-Real.log 2*(R*n) =
    -(R*Real.log 2-(ε*Real.log 2+ζ*γ))*n by ring]
  ring

end
end Flagship.Binary.Lift
