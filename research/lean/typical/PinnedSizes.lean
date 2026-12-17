import HighMomentPins

/-!
# Simultaneous control of extensions with an exponentially small relative error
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


theorem high_point (hn : 0 < n) (hz : 0 < Z) (hm : 0 < m)
    (he : Z^3 * ideal n 2 0 i ≤ Real.exp (Z⁻¹)^m)
    (hp : Moments.Light i l m ((Z^3)⁻¹) H) (hx : X ∈ layer i H) :
    ((grows H X l).card:ℝ) ≤ Real.exp (Z⁻¹) * ((1+(Z^3)⁻¹) * ideal n 2 i l) := by
  have hi := ideal_pos hn 2 i l
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)).mp
  have hx' : ((grows H X l).card:ℝ)^m ≤ powerSum H i l m :=
    single_le_sum (f:=fun E => ((grows H E l).card:ℝ)^m) (fun _ _ => by positivity) hx
  rw [mul_pow]
  refine hx'.trans ?_
  unfold Moments.Light at hp
  rw [inv_mul_le_iff₀ (by positivity : 0 < Z^3),←mul_assoc] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem enough_powers (hz : 1 ≤ Z) (ha : 2*a ≤ Z) :
    a ≤ (⌊Z^2⌋₊:ℝ)/Z ∧ 0 < ⌊Z^2⌋₊ := by
  have hp : 0 < Z := by linarith
  have hr : 1 ≤ ⌊Z^2⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hz)
  refine ⟨(le_div_iff₀ hp).mpr ?_,hr⟩
  have hr' : (1:ℝ) ≤ ⌊Z^2⌋₊ := by exact_mod_cast hr
  linarith [Nat.lt_floor_add_one (Z^2),mul_le_mul_of_nonneg_right ha hp.le]

def Precise (h j : ℕ) (Z : ℝ) (H : Graph n 2) :=
  Accurate j h ((Z^3)⁻¹) H ∧
    ∀ i ≤ h, ∀ X ∈ layer i H,
      ((grows H X (j-i)).card:ℝ) ≤
        Real.exp (Z⁻¹) * ((1+(Z^3)⁻¹) * ideal n 2 i (j-i))

theorem Margins.economy (m : Margins n j t h β γ σ Z) :
    (h+1:ℝ)*(Z^3)⁻¹ ≤ varianceRate (scale 2 n) := by
  have hz := m.zpos
  have hr := m.rpos
  have hh := m.tests
  have hl : (h:ℝ) ≤ Z/2 := by
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) h)
      (one_le_pow₀ (n:=h+1) m.lower)]
  have ht : (h:ℝ)+1 ≤ Z := by linarith [m.big]
  have hh' : scale 2 n ^ 4 ≤ Z := by linarith [m.poly]
  rw [varianceRate]
  field_simp
  calc
    _ ≤ Z*Z := by gcongr
    _ = Z^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ m.one (by decide)

end
end Typical.Survival
