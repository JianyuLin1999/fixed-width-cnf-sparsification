import MixSmall
import MixLoss
import MixParts

/-!
# Finite lower bounds for both integral price and avoidance loss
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

variable [NeZero r] {G₀ : Graph (Word r (n^3))}

theorem lower_cost (hn : 0 < n) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hg : Covers G₀ (family r (n^3) (n^2))) :
    (b-(r:ℝ)^2/n) * Fintype.card (Word r (n^3)) ≤ price (fun _ => b) G₀ := by
  have h := price_bound (W:=univ) (δ:=(r:ℝ)^2/n) (p:=fun _ => b)
    (fun _ => ⟨hb,hu⟩) (fun _ _ => subset_univ _) hg (fun _ _ h => by
      rw [card_univ]
      exact density hn h)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h]

theorem lower_loss (hn : 0 < n) (ht : 0 < t) (hs : 0 < s) :
    (t-s-(t+1/s)*((r:ℝ)^2/n))*Fintype.card (Word r (n^3)) ≤
      loss univ (fun _ => coin t) (family r (n^3) (n^2)) := by
  simpa only [card_univ] using space_bound (W:=univ) (H:=family r (n^3) (n^2))
    (δ:=(r:ℝ)^2/n) ht hs (fun _ he => (mem_family.mp he).1)
    (fun _ _ h => by rw [card_univ];exact density hn h)

theorem retention (hc : 1 ≤ ε * n)
    {E₀ : Finset (Word r (n^3))} (he : E₀ ∈ family r (n^3) (n^2)) :
    (1-ε) * (n:ℝ)^3 ≤
      (univ.filter (fun j => E₀ ∈ part r (n^3) (n^2) j)).card := by
  have h := occurrence he
  have h₁ : (n:ℝ)^3 ≤
      ((univ.filter (fun j => E₀ ∈ part r (n^3) (n^2) j)).card:ℝ) + (n:ℝ)^2 := by
    exact_mod_cast h
  linarith only [h₁,mul_le_mul_of_nonneg_right hc (sq_nonneg (n:ℝ))]

end
end Flagship.Containers.Routing.Rounding.Mixture
