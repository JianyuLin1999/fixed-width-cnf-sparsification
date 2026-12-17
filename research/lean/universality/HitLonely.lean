import HitTwoCuts

/-!
# Simultaneous independence in the bounded-uncovered regime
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

open Twins

def paired (Δ h : ℕ) (R : Finset (Host n)) :=
  ∃ G ∈ R, isolatedCount Δ G ≤ h ∧ ∃ E ∈ pairs n, E ⊆ unhit Δ G ∧ E ∈ G

def pairedRate (n Δ h : ℕ) := mean (pairs n) fun R => mark (paired Δ h R)

theorem paired_bound (hr : Run (pairs n) R) (hb : B ∈ R) (hf : B ∪ F ∈ R) (Δ h : ℕ) :
    mark (paired Δ h R) ≤ mark (isolatedCount Δ B ≤ h) + mark (¬isolatedCount Δ F ≤ 0)
      + lonelyEdges Δ B + conflict Δ B F := by
  rw [←conflict_self]
  have hn := conflict_nn Δ B B
  have hn' := conflict_nn Δ B F
  have ht := mark_nonneg (isolatedCount Δ B ≤ h)
  have ht' := mark_nonneg (¬isolatedCount Δ F ≤ 0)
  by_cases hh : paired Δ h R
  · rw [show mark (paired Δ h R) = 1 from if_pos hh]
    obtain ⟨G,hg,hc,E,he,hs,hm⟩ := hh
    rcases hr.chain hg hb with h'|h'
    · have hu := (count_anti h' Δ).trans hc
      have ho : mark (isolatedCount Δ B ≤ h) = 1 := if_pos hu
      linarith
    have hx := hs.trans (hit_more h' Δ)
    rcases hr.chain hg hf with h''|h''
    · rcases mem_union.mp (h'' hm) with hw|hw
      · linarith [conflict_one he hx hw]
      linarith [conflict_one he hx hw]
    have hl : ¬isolatedCount Δ F ≤ 0 := by
      intro hl
      have hu := card_le_card (hs.trans (hit_more (Finset.subset_union_right.trans h'') Δ))
      rw [(mem_powersetCard.mp he).2] at hu
      unfold isolatedCount at hl
      omega
    have ho : mark (¬isolatedCount Δ F ≤ 0) = 1 := if_pos hl
    linarith
  rw [show mark (paired Δ h R) = 0 from if_neg hh]
  linarith

theorem paired_estimate (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) (n Δ h : ℕ) :
    pairedRate n Δ h ≤ (coin (pairs n) p fun B => mark (isolatedCount Δ B ≤ h)) +
      missing n Δ q + (p + q) * binPrice (pairs n) p (isolatedCount Δ) 2 := by
  have ht := mixed_order
    (c:=fun B F R => mark (paired Δ h (early B (early F R))))
    (h':=fun B F _ => mark (isolatedCount Δ B ≤ h) + mark (¬isolatedCount Δ F ≤ 0)
      + lonelyEdges Δ B + conflict Δ B F)
    hp hu hq hv (W:=pairs n) fun B hb F hf R hr =>
      paired_bound ((hr.first_block hf).first_block hb) ((hr.first_block hf).includes hb)
      ((early_split _).mpr (.inr ⟨F,hr.includes hf,rfl⟩)) Δ h
  have hs : (mixed (pairs n) p q fun _ F _ => mark (¬isolatedCount Δ F ≤ 0)) =
      missing n Δ q := by simp [mixed,mean_const,coin_fixed,missing]
  rw [two_cuts (n:=n) p q (fun R => mark (paired Δ h R)),mixed_add,mixed_add,mixed_add,mixed_base,hs,mixed_base,conflict_mean] at ht
  unfold pairedRate
  linarith only [ht,lonely_mean hp hu n Δ]

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
