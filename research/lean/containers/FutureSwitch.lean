import FutureMessage

/-!
# An injective switch on the legal cube with the power tilt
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

theorem send_all (ht : 0 ≤ t) (hj : 4 ≤ j) (hq : 0 ≤ q) (ha : 512*q ≤ a)
    (hk : 2 ≤ k) (hm : k-s = drops k j) (hr : ranked H W k) :
    ∑ X ∈ inputs H W, mass H W a t j X * bill q (remain H (rare H W X t (cutoff j) s) X) ≤
    ∑ Y ∈ inputs H W, ∑ _ ∈ reports H W Y (k-s),
      mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s)) := by
  simp only [bill_sum,mul_sum]
  rw [sum_sigma',sum_sigma']
  apply pay_by_decoding _ _ _ _ (fun z => ⟨z.1 \ z.2.2,z.2.2⟩)
  · exact fun z _ => mul_nonneg (mass_nn (le_trans (by positivity) ha) ht _ _ _ _) (by positivity)
  intro z hz
  obtain ⟨X,F⟩ := z
  obtain ⟨hh,hf⟩ := mem_sigma.mp hz
  obtain ⟨Y,hy,T,hu,he,hc⟩ := message ht hj hq ha hk hm hr hh hf
  refine ⟨⟨Y,T,F⟩,mem_sigma.mpr ⟨hy,hu⟩,?_,hc⟩
  change (⟨Y \ F,F⟩ : (_ : Finset V) × Finset V) = ⟨X,F⟩
  rw [he]

theorem reports_size (hr : ranked H W k) (Y : Finset V) (m : ℕ) :
    (reports H W Y m).card ≤ (endings H W Y m).card * 2^k := by
  rw [reports,card_sigma]
  calc
    _ ≤ ∑ _ ∈ endings H W Y m, 2^k := by
      refine sum_le_sum fun T _ => ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (found_size (fun E he => (hr E he).2.2) _)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem absorb (hk : 2 ≤ k) :
    (1/16:ℝ)^k * 2^k * (2^k * 2) ≤ (1/2)^k := by
  have h : (2:ℝ) ≤ 2^k :=
    (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (2:ℝ)^k)) (by positivity : 0 ≤ (1/16:ℝ)^k * 2^k)).trans_eq ?_
  rw [←mul_pow,←mul_pow,←mul_pow]
  norm_num

end Sprinkle

end
end Flagship.Containers.Routing
