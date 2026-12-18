import OverlapCost

/-!
# The density of one layer of the covering array
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

theorem sphere_pos (hb : 2 < b) (hs : s ≤ t) : 0 < sphere t b s :=
  Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hs) (by positivity)) (pow_pos (by omega) _)

theorem sphere_le (hb : 2 < b) (s t : ℕ) : sphere t b s ≤ b^t := by
  let z : Word t b := fun _ => ⟨0,by omega⟩
  rw [←sphere_size hb.le z]
  exact (card_filter_le _ _).trans (by simp [Word])

theorem mass_id (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    scale t b s * sphere t b s * (t:ℝ)^t = term t s s * (b:ℝ)^t := by
  have hb₀ : (0:ℝ) < b := by positivity
  have hb₁ : (2:ℝ) < b := by exact_mod_cast hb
  have hp : 0 < 1-2/(b:ℝ) := sub_pos.mpr ((div_lt_one hb₀).mpr hb₁)
  have hu : unitCost b (s/(t:ℝ)) * (b-2) * t = ((t:ℝ)-s)*b := by
    unfold unitCost
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff hp.ne']
    field_simp
  have hv : pairCost b (s/(t:ℝ)) * 2 * t = (s:ℝ)*b := by
    unfold pairCost
    field_simp
  have ht' (x : ℝ) : x^t = x^(t-s)*x^s := by rw [←pow_add,Nat.sub_add_cancel hs]
  rw [ht' t, ht' b]
  unfold scale sphere term
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hb.le,
    Nat.cast_ofNat]
  calc
    _ = (t.choose s:ℝ) *
        (unitCost b (s/(t:ℝ))*(b-2)*t)^(t-s) * (pairCost b (s/(t:ℝ))*2*t)^s := by
          simp only [mul_pow]
          ring
    _ = _ := by rw [hu,hv,mul_pow,mul_pow]; ring

theorem inverse_fraction (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    (b:ℝ)^t ≤ (t+1) * scale t b s * sphere t b s := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (t:ℝ)^t by positivity)
  rw [mul_assoc ((t:ℝ)+1),mul_assoc ((t:ℝ)+1),mass_id hb ht hs]
  linarith only [mul_le_mul_of_nonneg_right (mode hs) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) t)]

end
end Flagship.Binary.Multiplicity
