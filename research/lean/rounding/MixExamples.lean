import MixUpper
import MixLower

/-!
# Sharpness even for arbitrarily high edge retention
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem choose_parameters (r : ℕ) (hb : 0 < b) (ht : 0 < t) (he : 0 < ε) :
    ∃ (n : ℕ) (s : ℝ), 0 < n ∧ 0 < s ∧ 1 ≤ ε*n ∧
      (1-ε)*b ≤ b-(r:ℝ)^2/n ∧ (1-ε)*t ≤ t-s-(t+1/s)*((r:ℝ)^2/n) := by
  let s := ε*t/2
  have hs : 0 < s := by unfold s;positivity
  let δ := min (ε*b) (s/(t+1/s))
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/ε) ((r:ℝ)^2/δ))
  have h₀ : (0:ℝ) < n := (show (0:ℝ) < 1/ε by positivity).trans ((le_max_left _ _).trans_lt hn)
  have h₂ : (r:ℝ)^2/n ≤ δ := by
    rw [div_le_iff₀ h₀,mul_comm δ]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans hn.le)
  have h₃ := h₂.trans (min_le_left _ _)
  have h₄ := (le_div_iff₀ (by positivity : 0 < t+1/s)).mp (h₂.trans (min_le_right _ _))
  refine ⟨n,s,by exact_mod_cast h₀,hs,?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp ((le_max_left _ _).trans hn.le)
  · linarith only [h₃]
  unfold s at *
  linarith only [h₄]

variable [NeZero r]

theorem sharp_examples (hb : 0 < b) (hu : b ≤ 1) (ht : 0 < t) (he : 0 < ε) :
    ∃ (m : ℕ) (H : Graph (Word r m)) (P : Fin m → Graph (Word r m)),
    0 < m ∧ (∀ E ∈ H, E.Nonempty ∧ E.card ≤ r ∧
      (1-ε)*m ≤ (univ.filter (fun j => E ∈ P j)).card) ∧
    (∀ G, Covers G H → (1-ε)*b*Fintype.card (Word r m) ≤ price (fun _ => b) G) ∧
    (1-ε)*t*Fintype.card (Word r m) ≤ loss univ (fun _ => coin t) H ∧
    ∀ j, P j ⊆ H ∧ loss univ (fun _ => coin t) (P j) ≤ t/r*Fintype.card (Word r m) ∧
      ∃ G, Covers G (P j) ∧ price (fun _ => b) G = b/r*Fintype.card (Word r m) := by
  obtain ⟨n,s,hn,hs,h₁,h₂,h₃⟩ := choose_parameters r hb ht he
  refine ⟨n^3,family r (n^3) (n^2),part r (n^3) (n^2),by positivity,?_,?_,?_,?_⟩
  · intro E hm
    refine ⟨(mem_family.mp hm).1,(mem_family.mp hm).2.1,?_⟩
    simpa only [Nat.cast_pow] using retention h₁ hm
  · exact fun G hg => (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans
      (lower_cost hn hb.le hu hg)
  · exact (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)).trans (lower_loss hn ht hs)
  exact fun j => ⟨filter_subset _ _,loss_part j ht,_,pins_part j _,price_part j _⟩

end
end Flagship.Containers.Routing.Rounding.Mixture
