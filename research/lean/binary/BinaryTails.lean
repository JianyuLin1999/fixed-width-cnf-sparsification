import BinaryWitnesses
import LargeAlphabet
import BinaryOptimality

/-!
# Exponential decay for small signed covers with arbitrary polynomial prefactor
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


theorem sizes (hh : 0 < h) : Tendsto (fun m : ℕ => m*h) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hh) tendsto_id

theorem absorbed {P : ℕ → ℝ} (hp : PolyBound P) (hh : 0 < h)
    (hg : ε*h*Real.log 2 < x*Real.log B) (hy : 0 < y) :
    ∀ᶠ m : ℕ in atTop, P (m*h) * (2:ℝ)^(ε*(m*h:ℕ)) *
      Real.exp (-(x*m)*Real.log B) < y := by
  obtain ⟨A,d,_,ha⟩ := hp
  have ht := (slow d (sub_pos.mpr hg)).const_mul (A*(h:ℝ)^d)
  rw [mul_zero] at ht
  filter_upwards [(sizes hh).eventually ha,ht.eventually_lt_const hy] with m hm hl
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_assoc,← Real.exp_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
  apply lt_of_eq_of_lt _ hl
  push_cast
  rw [mul_pow,show Real.log 2 * (ε * ((m:ℝ) * h)) + -(x * m) * Real.log B =
    -(x*Real.log B - ε*h*Real.log 2)*m by ring]
  ring

/-- One repeated positive input and one distribution work for every polynomial
prefactor and every required positive fraction of covered mass. -/
def Resists (ε D R : ℝ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∃ (F : ∀ m : ℕ, CNF (m*h)) (μ : ∀ m : ℕ, Law (m*h)) (p : ℕ → ℝ),
    (∀ m, 0 < p m ∧ Challenge (F m) (μ m) D R (p m)) ∧
    ∀ P, PolyBound P → ∀ y : ℝ, 0 < y →
      ∀ᶠ m : ℕ in atTop, P (m*h) * (2:ℝ)^(ε*(m*h:ℕ)) * p m < y

theorem Design.resists (ha : Design Y B δ) (hd : δ < 1)
    (hx : x ≤ 1) (hD : D ≤ (1-x)*(1-δ)*h/2) (hR : R < (1-δ)*h)
    (hg : ε*h*Real.log 2 < x*Real.log B) : Resists ε D R := by
  have hh : 0 < h := by have := ha.blocks; omega
  exact ⟨h,hh,fun m => input m Y,fun m => law m Y ha.alphabet,_,
    fun m => ⟨Real.exp_pos _,ha.challenge hd hx hD hR m⟩,fun _ hp _ hy => absorbed hp hh hg hy⟩

end
end Flagship.Binary
