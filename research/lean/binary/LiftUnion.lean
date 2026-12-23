import LiftRetention
import EnvelopeLower

/-!
# Weighted converse for covers with different numbers of existential bits
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ γ : ℝ}

def paid (a₀ : Fin l → ℕ) (ζ : ℝ) : ℝ := ∑ i, Real.exp (ζ*a₀ i)

theorem paid_nonneg (a₀ : Fin l → ℕ) (ζ : ℝ) : 0 ≤ paid a₀ ζ :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem projected_mass (μ : Law n) (V : ∀ i, Piece n (a₀ i)) :
    μ.mass (Tuned.projections a₀ V) ≤ ∑ i, μ.mass (Projected.Proj (V i)) := by
  unfold Law.mass
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
  apply sum_le_sum
  intro x _
  have hpos : ∀ i ∈ (univ : Finset (Fin l)),
      (0 : ℝ) ≤ if x ∈ Projected.Proj (V i) then μ.weight x else 0 := by
    intro i _
    split
    · exact μ.nonneg x
    · exact le_rfl
  by_cases hx : x ∈ Tuned.projections a₀ V
  · rw [if_pos hx]
    obtain ⟨i, hi⟩ := hx
    simpa only [if_pos hi] using single_le_sum hpos (mem_univ i)
  rw [if_neg hx]
  exact sum_nonneg hpos

theorem Prices.many (hd : Prices Y B D δ) (hd' : D ≤ Real.exp ζ)
    {V : ∀ i, Piece (m*h) (a₀ i)}
    (hw : ∀ i, Projected.Width (V i) 2)
    (hs : Tuned.projections a₀ V ⊆ sol (input m Y))
    (hm : paid a₀ ζ * Real.exp (-(x*m)*Real.log B) <
      (law m Y hd.alphabet).mass (Tuned.projections a₀ V)) :
    ∃ i, ((deficient Y (observed (V i)) δ).card:ℝ) < x*m := by
  by_contra! hall
  have hb : 0 < B := zero_lt_one.trans_le hd.bias
  apply hm.not_ge
  apply (projected_mass _ _).trans
  rw [paid,sum_mul]
  apply sum_le_sum
  intro i _
  refine (hd.one (hw i) (fun _ hx => hs ⟨i,hx⟩)).trans ?_
  rw [div_eq_mul_inv,neg_mul,Real.exp_neg]
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · rw [mul_comm ζ,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hd.bit) hd' _
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right (hall i) (Real.log_nonneg hd.bias)
  simpa only [Real.exp_nat_mul, Real.exp_log hb] using Real.exp_le_exp.mpr hh

/-- Quantitative obstruction on one law and one input, including partial coverage. -/
structure Curve (F : CNF n) (μ : Law n) (ε x α ζ R : ℝ) : Prop where
  positive : positiveInput 2 F
  full : μ.mass (sol F) = 1
  obstruction : ∀ {l : ℕ} {a₀ : Fin l → ℕ} (V : ∀ i, Piece n (a₀ i)),
    (∀ i, Projected.Width (V i) 2) → Tuned.projections a₀ V ⊆ sol F →
    paid a₀ ζ < μ.mass (Tuned.projections a₀ V) * (2:ℝ)^(R*n) →
    ∃ i, Dominates F (observed (V i)) ε x α

theorem charge (hm : paid a₀ ζ < y * (2:ℝ)^(R*(m*h:ℕ))) (hy : 0 ≤ y)
    (hg : R*h*Real.log 2 < x*Real.log B) :
    paid a₀ ζ * Real.exp (-(x*m)*Real.log B) < y := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hm (Real.exp_pos _))
  rw [mul_assoc,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_add]
  apply mul_le_of_le_one_right hy
  rw [Real.exp_le_one_iff,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hg.le (Nat.cast_nonneg (α := ℝ) m)]

end
end Flagship.Binary.Lift
