import PinSavings

/-!
# A single tileable complement for both objectives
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

theorem low_option (hp : Controls n K d Δ D b ρ α η)
    (hr : 0 < r) (hm : Z.card + r = m) (hz : Z.card ≤ K)
    (hs : s ≤ r) (hs' : s ≤ n) (hn : 0 < n) (hu : rich G d Z s)
    (ha : Patch J G₀ X Z e (α+4*η)) (ho : One J ρ)
    (hl : admissibleCover G₀ Λ) (hΛ : ∀ C ∈ Λ, One C ρ)
    (hc : Routing.bill (rate n (α+2*η)) Λ ≤ m)
    (he : Disjoint (Z \ X) (exceptional (rate n (α+2*η)) Λ)) :
    ∃ U ∈ options G d Z s, total r Δ (trial D U (away Z Λ)) ≤ Pivot.budget b d*r ∧
      tally m r Δ Z (chosen Z D U (touched J Z e Λ)) ≤ 1/64 := by
  have hm' := lift_size hz hr hm
  have h₁ : away Z Λ ⊆ Λ := filter_subset ..
  have h₂ : touched J Z e Λ ⊆ Λ := filter_subset ..
  have hq : α+4*η ≤ 1/ρ := by linarith [hp.gap,hp.pos]
  have hb := budget_pos hp.space hp.size
  refine two_bounds hs' hu (by positivity) (by norm_num)
    (fun _ => sum_nonneg (fun _ _ => price_nn ..)) (fun _ => tally_nn ..) ?_ ?_
  · exact free_mean hp hn hr hm' hs (valid_sub hl h₁) (fun C h => hΛ C (h₁ h))
      ((away_price (rate_pos hn _).le Z Λ).trans hc)
  exact fixed_mean hp hn hr hm' hs hz (valid_sub hl h₂)
    (touch_lock ha hl ho hp.density hq) (touch_price hn hp.half ha hl he)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
