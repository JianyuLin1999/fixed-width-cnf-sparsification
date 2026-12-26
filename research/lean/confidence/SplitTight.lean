import SplitGraph

/-!
# Every row in a full binary partition has unit price
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem cut_lt (m : ℕ) : cut m < (2:ℝ)^m := by
  have he : (5/2:ℝ) < (2:ℝ)^((3:ℝ)/2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  unfold cut
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,←mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left he (by positivity))

theorem Family.full (h : Family W w f (m+1)) (hh : J.card = 2^(m+1)) :
    Complementary f J := by
  apply h.has_split
  · rw [hh]
    exact one_lt_pow₀ (by decide) (by omega)
  have hu : left W w f (m+1) J ≤ ((m+1:ℕ):ℝ) := by
    push_cast
    exact sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  rw [hh,Nat.cast_pow,Nat.cast_ofNat]
  exact (cut_mono hu).trans_lt (cut_lt (m+1))

theorem Family.at_half (h : Family W w f (m+1)) (hp : RowAt f J P) :
    P.card ≤ 2^m ∧ 1 ≤ mass w (core W f P) := by
  have hu : left W w f (m+1) J ≤ m+1 :=
    sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  have he : left W w f (m+1) P ≤ m := by linarith [h.price_drop hp]
  have hl := (h.binary P).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [Real.rpow_natCast] at hl
  unfold left at he
  exact ⟨by exact_mod_cast hl,by linarith⟩

theorem Family.tight (h : Family W w f (m+1)) (hp : RowAt f J P) (hc : P.card = 2^m) :
    mass w (core W f P) = 1 := by
  have he := h.binary P
  rw [hc,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast] at he
  have hl : (m:ℝ) ≤ left W w f (m+1) P := by
    by_contra! hh
    exact he.not_gt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh)
  unfold left at hl
  linarith [(h.at_half hp).2]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
