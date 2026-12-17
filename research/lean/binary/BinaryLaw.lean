import BinaryRetention

/-!
# A strong converse with an individual price for every deficient block
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


theorem sample_nonempty (m : ℕ) (hp : 0 < M) :
    (univ : Finset (Fin m → Fin M)).Nonempty := ⟨fun _ => ⟨0,hp⟩,mem_univ _⟩

def law (m : ℕ) (Y : Alphabet h M) (hp : 0 < M) : Law (m*h) :=
  sampleLaw (sample_nonempty m hp) (sample Y)

theorem full_law (m : ℕ) (Y : Alphabet h M) (hp : 0 < M) :
    (law m Y hp).mass (sol (input m Y)) = 1 := by
  rw [law,sampleLaw_mass,filter_eq_self.mpr (fun w _ => sample_sol Y w)]
  exact div_self (by exact_mod_cast (card_pos.mpr (sample_nonempty m hp)).ne')

theorem Design.one_piece (hd : Design Y B δ) (hw : width 2 G) (hs : sol G ⊆ sol (input m Y)) :
    (law m Y hd.alphabet).mass (sol G) ≤ (B ^ (deficient Y G δ).card)⁻¹ := by
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hd.bias
  have hm := hd.alphabet
  rw [law,sampleLaw_mass,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hd.retention hw hs

theorem Design.many (hd : Design Y B δ) {G : Fin l → CNF (m*h)}
    (hw : ∀ i, width 2 (G i)) (hs : covered G ⊆ sol (input m Y))
    (hm : (l:ℝ) * Real.exp (-(x*m) * Real.log B) < (law m Y hd.alphabet).mass (covered G)) :
    ∃ i, ((deficient Y (G i) δ).card:ℝ) < x*m := by
  by_contra! hall
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hd.bias
  apply hm.not_ge
  apply (mass_union_le _ _).trans
  rw [show (l:ℝ) * Real.exp (-(x*m) * Real.log B) =
     ∑ _i : Fin l, Real.exp (-(x*m) * Real.log B) by simp]
  apply sum_le_sum
  intro i _
  refine (hd.one_piece (hw i) (fun _ hx => hs ⟨i,hx⟩)).trans ?_
  rw [neg_mul,Real.exp_neg]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right (hall i) (Real.log_nonneg hd.bias)
  simpa only [Real.exp_nat_mul, Real.exp_log hb] using Real.exp_le_exp.mpr hh

end
end Flagship.Binary
