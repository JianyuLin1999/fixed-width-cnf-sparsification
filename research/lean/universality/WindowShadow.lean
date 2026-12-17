import WindowTail

/-!
# From fixed sets of labels to binomial moments
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem stars_eventually (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin n), S.card = s →
      ∀ H : Host n, fans Δ S ⊆ H → H ⊆ touches Δ S →
        Real.exp (-s*(Real.log n+x) - starError n Δ s x) ≤
          coin (pairs n) (window n Δ x) (shield complete H) ∧
        coin (pairs n) (window n Δ x) (shield complete H) ≤
          Real.exp (-s*(Real.log n+x) + starError n Δ s x) := by
  filter_upwards [window_bounds hΔ x, power_thin_twice hΔ, overlap_eventually_twice hΔ,
    (fade_zero Δ).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop (0:ℕ)] with n hw hp he ha hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
  obtain ⟨hy,hz⟩ := hp _ h₁ h₂
  exact fun _ hs _ hf ht => stars_exp hΔ hn hs h₁ h₃ h₄ ha hy hz (he _ h₁ h₂) hf ht

def isolatedCount (Δ : ℕ) (G : Host n) := (unhit Δ G).card

theorem choose_unhit (G : Host n) (Δ s : ℕ) :
    ((isolatedCount Δ G).choose s:ℝ) =
      ∑ S ∈ layer n s, shield complete (touches Δ S) G := by
  simp_rw [shield_set]
  rw [sum_mark]
  have ht : (layer n s).filter (fun S => S ⊆ unhit Δ G) = powersetCard s (unhit Δ G) := by
    ext S
    simp [layer,mem_powersetCard,and_comm]
  rw [ht,card_powersetCard]
  rfl

theorem choose_mean (n Δ s : ℕ) (p : ℝ) :
    binPrice (pairs n) p (isolatedCount Δ) s =
      ∑ S ∈ layer n s, coin (pairs n) p (shield complete (touches Δ S)) := by
  unfold binPrice
  simp_rw [choose_unhit]
  exact coin_sum _ _ _ (fun S => shield complete (touches Δ S))

theorem squeeze_moment (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (n.choose s:ℝ)*Real.exp (-s*(Real.log n+x) - starError n Δ s x) ≤
        binPrice (pairs n) (window n Δ x) (isolatedCount Δ) s ∧
      binPrice (pairs n) (window n Δ x) (isolatedCount Δ) s ≤
        (n.choose s:ℝ)*Real.exp (-s*(Real.log n+x) + starError n Δ s x) := by
  filter_upwards [stars_eventually hΔ x s] with n he
  have h (S) (hs : S ∈ layer n s) :=
    he S (mem_powersetCard.mp hs).2 _ (fans_sub ..) Subset.rfl
  rw [choose_mean]
  have hc : (layer n s).card = n.choose s := by simp [layer,card_powersetCard]
  constructor
  · simpa only [sum_const,hc,nsmul_eq_mul] using
      sum_le_sum (s:=layer n s) fun S hs => (h S hs).1
  · simpa only [sum_const,hc,nsmul_eq_mul] using
      sum_le_sum (s:=layer n s) fun S hs => (h S hs).2


end
end Flagship.Containers.Routing.Universality.Pivot
