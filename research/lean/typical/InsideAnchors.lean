import SplitMask
import RankCover

/-!
# A fixed priority subset, with monochromatic anchors only there
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}
open Ranks (initial)

def localList (n m q k : ℕ) := (listAnchors n (m+1) q).filter fun X => X ⊆ initial n k

theorem local_sets (n m q k : ℕ) : localList n m q k ⊆ sets n (m+1) := by
  intro X hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp (mem_filter.mp hx).1
  exact mem_sets.mpr (mem_powersetCard.mp h).2

theorem initial_card (hk : k ≤ n) : (initial n k).card = k := by
  refine le_antisymm (Ranks.initial_le _ _) ?_
  by_cases hzero : n = 0
  · omega
  rw [← card_range k]
  apply card_le_card_of_injOn (fun v => if h : v < n then (⟨v,h⟩ : Fin n) else
    (Classical.choice (show Nonempty (Fin n) from by exact Fin.pos_iff_nonempty.mp (by omega))))
  · intro v hv
    have h := mem_range.mp hv
    simp [initial,h.trans_le hk,h]
  intro u hu v hv hx
  simpa [(mem_range.mp hu).trans_le hk,(mem_range.mp hv).trans_le hk] using hx

theorem within (n q i k : ℕ) : (bucket n q i ∩ initial n k).card ≤ k/q+1 := by
  apply le_trans _ (card_range (k/q+1)).le
  apply card_le_card_of_injOn (fun v : Fin n => v.val/q)
  · intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show v.val < k from (mem_filter.mp (mem_inter.mp hv).2).2).le))
  intro v hv w hw h
  have hv' := (mem_filter.mp (mem_inter.mp hv).1).2
  have hw' := (mem_filter.mp (mem_inter.mp hw).1).2
  change v.val/q = w.val/q at h
  apply Fin.ext
  have e := Nat.mod_add_div v.val q
  rw [hv',h,← hw'] at e
  exact e.symm.trans (Nat.mod_add_div w.val q)


theorem within_bound (n m q k : ℕ) : (localList n m q k).card ≤ count k (m+1) q := by
  have hs : localList n m q k ⊆ (range q).biUnion (fun i =>
      (bucket n q i ∩ initial n k).powersetCard (m+1)) := by
    intro X hx
    obtain ⟨hm,hp⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hm
    obtain ⟨hh,hc⟩ := mem_powersetCard.mp hx
    exact mem_biUnion.mpr ⟨i,hi,mem_powersetCard.mpr ⟨subset_inter hh hp,hc⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  have hh (i) (_ : i ∈ range q) : ((bucket n q i ∩ initial n k).powersetCard (m+1)).card ≤
      (k/q+1).choose (m+1) := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (within n q i k)
  apply (sum_le_sum hh).trans_eq
  rw [sum_const,card_range,smul_eq_mul,count]

end
end Typical.Buckets
