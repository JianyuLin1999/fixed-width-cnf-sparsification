import ReachMessages

/-!
# A local bound for switch suffixes of arbitrary length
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


namespace Reach


theorem ending_total (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hu : 2*q ≤ t)
    (hy : Legal H Y) (hm : 0 < m) (hd : m = drops k j) (hn : Near H L)
    (hz : 1024 ≤ (2:ℝ)^j) (hv : 64*(L * chance t) ≤ 2^j) :
    (tightEnds H W Y m).card * q^m ≤
      (2:ℝ)^k * (2*(q/t) * D H W t Y) := by
  have hh := D_nn ht.le hy W
  have ho : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  by_cases he : m = 1
  · refine le_trans (mul_le_mul_of_nonneg_right
      (show ((tightEnds H W Y m).card:ℝ) ≤ (endings H W Y m).card by
        exact_mod_cast card_le_card (filter_subset _ _)) (by positivity : 0 ≤ q^m)) ?_
    rw [he,singleton_end,pow_one]
    calc
      _ ≤ (blocked H W Y).card * q := by gcongr; exact card_image_le
      _ = (q/t) * ((blocked H W Y).card*t) := by field_simp
      _ ≤ (q/t) * D H W t Y := mul_le_mul_of_nonneg_left (blocked_cost ht hy W) (by positivity)
      _ ≤ 2 * (q/t) * D H W t Y := by linarith [show 0 ≤ q/t*D H W t Y by positivity]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) ho
  let A := tightEnds H W Y m
  let h := (2:ℝ)^j/64
  have hn' : Near A L := hn.down fun F hf => (mem_filter.mp hf).2
  have h₁ : 1 ≤ h := by unfold h; linarith
  have h₂ : L * chance t ≤ m*h := by
    refine le_trans (by unfold h; linarith : L*chance t ≤ h)
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm))
  have h₃ : ∀ F ∈ A, F ⊆ W ∧ F.card = m :=
    fun F hf => mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hf).1).1
  have hv' := near_pack ht.le hy h₁ hn' h₂ h₃ (fun F hf => by
    rw [Z_zero (mem_filter.mp (mem_filter.mp hf).1).2]
    exact mul_nonneg (by norm_num) (Z_nonneg ht.le H W Y))
  have hs : 16 * (16*h)^m ≤ (2:ℝ)^k := by
    have h₄ : (16:ℝ) ≤ 4^m :=
      le_trans (by norm_num : (16:ℝ) ≤ 4^2) (pow_le_pow_right₀ (by norm_num) (by omega))
    refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans ?_
    rw [←mul_pow,show 4*(16*h) = (2:ℝ)^j by unfold h;ring,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rw [show m = k/j by unfold drops at hd;omega]
                                              exact Nat.mul_div_le _ _)
  have hp := chance_half ht.le ht'
  have hp' := chance_nn ht.le
  have hw : q^m ≤ 2*(q/t)*chance t^m := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ,pow_succ]
    refine (mul_le_mul (pow_le_pow_left₀ hq (by linarith : q ≤ chance t) l)
      (show q ≤ 2*(q/t)*chance t from ?_) hq (by positivity)).trans_eq (by ring)
    have he' := mul_le_mul_of_nonneg_left hp (div_nonneg hq ht.le)
    rw [div_mul_cancel₀ _ ht.ne'] at he'
    linarith
  calc
    _ ≤ A.card * (2*(q/t)*chance t^m) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2*(q/t) * (A.card * chance t^m) := by ring
    _ ≤ 2*(q/t) * ((2:ℝ)^k * D H W t Y) :=
      mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_right hs hh)) (by positivity)
    _ = _ := by ring


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
