import LastShortage

/-!
# Comparison on paths with two independent initial edge sets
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

theorem after_cut (hr : Run (pairs n) R) (hs : 0 < s)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : Pin.Boost (n-s+1) (n-s) Δ (Pin.sizeAt (n-s) Δ) q)
    (B : Host n) :
    (coin (pairs n) q fun A => mark (delayed Δ s B R A)) ≤
      Twins.toll Δ s (fee Δ s n) B R := by
  refine (coin_mono hq hu (fun A _ => enumeration Δ s B R A)).trans ?_
  rw [coin_sum (layer n s) _ _ (fun S A => mark (S ⊆ unhit Δ B) * mark (incident Δ s S R A))]
  unfold Twins.toll
  refine sum_le_sum fun S hS => ?_
  rw [coin_factor]
  exact mul_le_mul_of_nonneg_left
    (incident_cost hr (mem_powersetCard.mp hS).2 hs hq hu hb) (mark_nonneg _)

theorem mixed_delay (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 < s)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : Pin.Boost (n-s+1) (n-s) Δ (Pin.sizeAt (n-s) Δ) q) :
    (mixed (pairs n) p q fun B A R => mark (delayed Δ s B (early B R) A)) ≤
      trial n p (Twins.toll Δ s (fee Δ s n)) := by
  unfold mixed trial
  refine coin_mono hp hp' fun B hB => ?_
  rw [←mean_coin _ _ _ (fun R A => mark (delayed Δ s B (early B R) A))]
  exact mean_order fun R hR => after_cut (hR.first_block hB) hs hq hu hb B

def failure (Δ s : ℕ) (R : Finset (Host n)) :=
  ¬(Δ+1) ∣ (n-s+1) ∧
    ∃ G ∈ R, isolatedCount Δ G = s ∧ ¬UniversalOn G (n-s+1) Δ

def failureRate (n Δ s : ℕ) := mean (pairs n) fun R => mark (failure Δ s R)

theorem routes (Δ s : ℕ) (B A : Host n) (R : Finset (Host n)) :
    mark (failure Δ s (early (B ∪ A) R)) ≤
      mark (isolatedCount Δ (B ∪ A) ≤ s) +
        (mark (mismatch Δ B A R) + mark (delayed Δ s B (early B R) A)) := by
  refine le_trans (split_le (B:=isolatedCount Δ (B ∪ A) ≤ s)
    (C:=mismatch Δ B A R ∨ delayed Δ s B (early B R) A) ?_) (add_le_add_right (split_le id) _)
  rintro ⟨_,G,hg,hc,hu⟩
  rcases (early_split _).mp hg with h|⟨H,hh,rfl⟩
  · obtain ⟨H,_,rfl⟩ := mem_image.mp h
    exact Or.inl ((count_anti inter_subset_right Δ).trans hc.le)
  right
  by_cases h : mismatch Δ B A R
  · exact .inl h
  have he : unhit Δ (B ∪ H) = unhit Δ (B ∪ A ∪ H) := by
    refine Subset.antisymm ?_ (hit_more (union_subset_union subset_union_left Subset.rfl) _)
    intro v hv
    exact Classical.byContradiction (fun hn => h ⟨H,hh,v,hv,hn⟩)
  refine .inr ⟨B ∪ H,(early_split _).mpr (.inr ⟨H,hh,rfl⟩),subset_union_left,?_,?_⟩
  · unfold isolatedCount
    rw [he];exact hc
  rwa [union_right_comm]

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
