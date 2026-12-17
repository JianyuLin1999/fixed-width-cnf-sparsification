import HitTrial

/-!
# A deletion inequality requiring only the mean count and the ordinary process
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

theorem trial_projection (hp : 0 ≤ p) (hu : p ≤ 1) (Δ : ℕ) (hs : U.card = k) :
    (trial n p fun B R => mark (gapAfter Δ B R U) + (intact Δ B R U).card) ≤
      ordinaryRate (n-k) Δ + avgZ (n-k) Δ p := by
  obtain ⟨σ,hσ⟩ := embed_onto (show (univ \ U).card = n-k by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs])
  refine le_trans (trial_order (c:=fun B R => mark (gapAfter Δ B R U) + (intact Δ B R U).card)
    (d':=fun B R => mark (ordinary Δ (subrun σ R)) + isolatedCount Δ (inside σ B))
    hp hu fun B _ R hr _ => gap_pointwise hr hσ B Δ) ?_
  rw [trial_add,trial_ordering,trial_base]
  exact le_of_eq (congrArg₂ (· + ·)
    (mean_project (Finset.map_injective σ) (respects σ) (fun D => mark (ordinary Δ D)))
    (coin_project (Finset.map_injective σ) (respects σ) p
      (fun A => (isolatedCount Δ A:ℝ))))

theorem trial_bound (hn : 0 < n) (hk : k ≤ n) (hp : 0 ≤ p) (hu : p ≤ 1) (Δ : ℕ) :
    deficitRate n Δ k p + 16 * avgZ n Δ p ≤
      16 * (ordinaryRate (n-k) Δ + avgZ (n-k) Δ p) +
      16 * ↑(Δ+1:ℕ) * ((k:ℝ)/n) * avgZ n Δ p := by
  let L := layer n k
  have h : (0:ℝ) < L.card := by
    simp only [L,layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos hk)
  have ht := trial_order
    (c:=fun B R => (L.card:ℝ) * (mark (deficit Δ k B R) + 16 * (isolatedCount Δ B)))
    (d':=fun B R => 16 * ∑ U ∈ L, (mark (gapAfter Δ B R U) + (intact Δ B R U).card) +
      L.card * ((16 * ↑(Δ+1:ℕ) * ((k:ℝ)/n)) * (isolatedCount Δ B)))
    hp hu (fun B _ R hr _ => deficit_aggregate hn hr B Δ k)
  rw [trial_mul,trial_add,trial_add,trial_mul,trial_base,trial_mul,trial_sum p L
      (fun U B R => mark (gapAfter Δ B R U) + (intact Δ B R U).card),
      trial_mul,trial_mul,trial_base] at ht
  have hs := sum_le_sum (s:=L) fun U hU => trial_projection hp hu Δ (mem_powersetCard.mp hU).2
  rw [sum_const,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ h
  unfold avgZ deficitRate at *
  linarith only [ht,hs]

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
