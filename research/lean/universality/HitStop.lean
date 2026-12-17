import HitTrackBound

/-!
# Every covered stage in the full process succeeds outside three events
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

def late (Δ : ℕ) (R : Finset (Host n)) :=
  ∃ G ∈ R, isolatedCount Δ G ≤ 0 ∧ ¬AllDegree G Δ

def lateRate (n Δ : ℕ) := mean (pairs n) fun R => mark (late Δ R)

theorem count_anti (h : G ⊆ H) (Δ : ℕ) : isolatedCount Δ H ≤ isolatedCount Δ G :=
  card_le_card (hit_more h Δ)

theorem late_cases (Δ : ℕ) (B A : Host n) (R : Finset (Host n)) :
    mark (late Δ (early (B ∪ A) R)) ≤
      mark (isolatedCount Δ (B ∪ A) ≤ 0) +
        (mark (mismatch Δ B A R) + mark (behind Δ B (early B R) A)) := by
  refine le_trans (split_le (B:=isolatedCount Δ (B ∪ A) ≤ 0)
    (C:=mismatch Δ B A R ∨ behind Δ B (early B R) A) ?_) (add_le_add_right (split_le id) _)
  rintro ⟨G,hg,hc,hu⟩
  rcases (early_split _).mp hg with hp|⟨H,hh,rfl⟩
  · obtain ⟨H,_,rfl⟩ := mem_image.mp hp
    exact Or.inl ((count_anti inter_subset_right Δ).trans hc)
  right
  by_cases h : isolatedCount Δ (B ∪ H) ≤ 0
  · refine Or.inr ⟨B ∪ H,(early_split _).mpr (Or.inr ⟨H,hh,rfl⟩),subset_union_left,h,?_⟩
    rwa [union_right_comm]
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_not_ge h)
  exact Or.inl ⟨H,hh,v,hv,fun hm => not_lt_of_ge hc (card_pos.mpr ⟨_,hm⟩)⟩

def behindRate (n Δ : ℕ) (p q : ℝ) :=
  mixed (pairs n) p q fun B A R => mark (behind Δ B (early B R) A)

theorem behind_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1)
    (hg : Boost n Δ k q) :
    behindRate n Δ p q ≤ deficitRate n Δ k p + 2 * slack n := by
  unfold behindRate mixed deficitRate trial
  conv_rhs => rhs; rw [←coin_fixed (pairs n) p (2*slack n)]
  rw [←coin_plus]
  apply coin_mono hp hu
  intro B hb
  rw [←mean_coin _ _ _ (fun R A => mark (behind Δ B (early B R) A)),
      ←mean_const (pairs n) (2*slack n),←mean_add]
  exact mean_order fun R hR => behind_cost (hR.first_block hb) B hq hv hg

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
