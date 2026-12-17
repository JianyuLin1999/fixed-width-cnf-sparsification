import FuturePieces

/-!
# The large part of a difference can be transferred to the tilted sample
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

def mass (H : Graph V) (W : Finset V) (a t : ℝ) (j : ℕ) (X : Finset V) :=
  odds a ^ X.card * tilt H W t (4*j) X

theorem mass_nn (ha : 0 ≤ a) (ht : 0 ≤ t) (H : Graph V) (W X : Finset V) (j : ℕ) :
    0 ≤ mass H W a t j X :=
  mul_nonneg (pow_nonneg (odds_nonneg ha) _) (tilt_nn ht _ _ _ _)

theorem compare (ht : 0 ≤ t) (hj : 4 ≤ j)
    (hv : cutoff j ^ U.card * Z H W t X ≤ Z H W t (X ∪ U)) :
    (1/2:ℝ)^U.card * tilt H W t (4*j) X ≤ tilt H W t (4*j) (X ∪ U) := by
  have hm : 0 < 4*j := by omega
  refine (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (tilt_nn ht _ _ _ _))
    (tilt_nn ht _ _ _ _) hm.ne').mp ?_
  rw [mul_pow,tilt_pow ht hm,tilt_pow ht hm,← pow_mul,mul_comm U.card,pow_mul]
  exact hv

theorem pay_move (ht : 0 ≤ t) (hj : 4 ≤ j) (hq : 0 ≤ q) (ha : 512*q ≤ a)
    (hd : Disjoint X U) (hu : k ≤ 2*U.card) (he : F.card = U.card + m)
    (hv : cutoff j ^ U.card * Z H W t X ≤ Z H W t (X ∪ U)) :
    mass H W a t j X * q^F.card ≤
      mass H W a t j (X ∪ U) * ((1/16:ℝ)^k * q^m) := by
  have hp : 0 ≤ odds a := odds_nonneg (le_trans (by positivity) ha)
  have hl : q ≤ odds a * (1/2:ℝ) * (1/16:ℝ)^2 := by
    unfold odds; linarith [Real.add_one_le_exp a]
  have hv' := compare ht hj hv
  have hx := tilt_nn ht H W X (4*j)
  have hy := tilt_nn ht H W (X ∪ U) (4*j)
  rw [mass,mass,he,pow_add,card_union_of_disjoint hd,pow_add]
  calc
    _ ≤ odds a^X.card * tilt H W t (4*j) X *
        ((odds a * (1/2:ℝ) * (1/16:ℝ)^2)^U.card * q^m) := by gcongr
    _ = odds a^X.card * odds a^U.card *
        ((1/2:ℝ)^U.card * tilt H W t (4*j) X) * ((1/16:ℝ)^(2*U.card) * q^m) := by
      rw [mul_pow,mul_pow,pow_mul]
      ring
    _ ≤ _ := by
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hu
      gcongr

end Sprinkle

end
end Flagship.Containers.Routing
