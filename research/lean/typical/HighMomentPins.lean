import PriceLaw

/-!
# A growing moment for every small anchor simultaneously
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}


theorem Sparse.increase (hs : Sparse n 2 i l 2 a ((Z^3)⁻¹^4))
    (ho : 1 ≤ Z) (hb : (m:ℝ) ≤ Z^2) :
    Sparse n 2 i l m a ((Z^3)⁻¹) := by
  have hz : 0 < Z := by linarith
  have ha := hs.nonneg
  have h₁ : (l:ℝ)*(m*l*l*a/n) ≤ (Z^3)⁻¹ := by
    calc
      _ ≤ Z^2 * (l*(2*l*l*a/n)) := by
        rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (l:ℝ)*(Z^2*l*l*a) := by gcongr
          _ ≤ _ := by nlinarith [show 0 ≤ (l:ℝ)*(Z^2*l*l*a) by positivity]
      _ ≤ Z^2 * ((Z^3)⁻¹^4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.cast_ofNat] using hs.small
      _ ≤ _ := by
        rw [inv_pow,←pow_mul]
        field_simp
        exact pow_le_pow_right₀ ho (by decide)
  refine ⟨hs.size,ha,by positivity,hs.secant,?_,h₁⟩
  by_cases hl : l = 0
  · simp [hl]
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  exact (le_mul_of_one_le_left (by positivity) hl').trans
    (h₁.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ho)))

theorem ideal_raw (n i : ℕ) : ideal n 2 0 i ≤ (n:ℝ)^i := by
  rw [ideal,volume_root (by decide : 0 < 2)]
  exact (div_le_self (by positivity) (show (1:ℝ) ≤ i.factorial by
    exact_mod_cast Nat.factorial_pos i)).trans
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))

theorem exponential_cover (hn : 0 < n) (hr : 0 < scale 2 n) (hc : c < 1)
    (hz : Z = large c n) (hi : i ≤ h)
    (hm : ((h:ℝ)+3)*scale 2 n ≤ (m:ℝ)/Z) :
    Z^3 * ideal n 2 0 i ≤ Real.exp (Z⁻¹)^m := by
  have hx : (n:ℝ) ≤ Real.exp (scale 2 n) := by
    rw [←Real.log_le_iff_le_exp (by positivity),←graph_log hn]
    exact mul_le_of_le_one_left hr.le (by linarith [Real.log_two_lt_d9])
  have hy : Z ≤ Real.exp (scale 2 n) := by
    rw [hz,large,Real.exp_le_exp]
    exact mul_le_of_le_one_left hr.le hc.le
  have ht : ideal n 2 0 i ≤ Real.exp (scale 2 n)^h :=
    (ideal_raw n i).trans ((pow_le_pow_left₀ (by positivity) hx i).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hr.le) hi))
  have hZ : 0 < Z := hz.symm ▸ (Real.exp_pos _)
  apply (mul_le_mul (pow_le_pow_left₀ hZ.le hy 3) ht (ideal_pos hn _ _ _).le (by positivity)).trans
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,
    ←div_eq_mul_inv]
  push_cast
  linarith

end
end Typical.Survival
