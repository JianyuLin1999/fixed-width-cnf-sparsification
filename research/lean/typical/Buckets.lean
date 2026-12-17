import TableUpper

/-!
# Covering long sets by a small family of anchors

Only anchors contained in one colour class are needed. Splitting the
vertices as evenly as possible gives an explicit bound with all integer
rounding retained.
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j Q t : ℕ} {H : Graph n 2} {Y : Point n}

def bucket (n q i : ℕ) : Point n := univ.filter fun v => v.val % q = i

def listAnchors (n m q : ℕ) := (range q).biUnion fun i => (bucket n q i).powersetCard m

def count (n m q : ℕ) := q * (n/q+1).choose m

theorem bucket_card (n q i : ℕ) : (bucket n q i).card ≤ n/q+1 := by
  apply le_trans _ (card_range (n/q+1)).le
  apply card_le_card_of_injOn (fun v : Fin n => v.val/q)
  · intro v _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le))
  intro v hv w hw h
  have hv' := (mem_filter.mp hv).2
  have hw' := (mem_filter.mp hw).2
  change v.val/q = w.val/q at h
  apply Fin.ext
  have e := Nat.mod_add_div v.val q
  rw [hv',h,← hw'] at e
  exact e.symm.trans (Nat.mod_add_div w.val q)

theorem num_anchors (n m q : ℕ) : (listAnchors n m q).card ≤ count n m q := by
  apply card_biUnion_le.trans
  have hh (i) (_ : i ∈ range q) : ((bucket n q i).powersetCard m).card ≤
      (n/q+1).choose m := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (bucket_card n q i)
  apply (sum_le_sum hh).trans_eq
  rw [sum_const,card_range,smul_eq_mul,count]

theorem pigeonhole (hq : 0 < q) (h : q*m < Y.card) :
    ∃ X ∈ listAnchors n (m+1) q, X ⊆ Y := by
  have hs : Y ⊆ (range q).biUnion (fun i => Y ∩ bucket n q i) := by
    intro v hv
    exact mem_biUnion.mpr ⟨v.val%q,mem_range.mpr (Nat.mod_lt v.val hq),mem_inter.mpr
      ⟨hv,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  have hl : ∃ i ∈ range q, m < (Y ∩ bucket n q i).card := by
    by_contra! hu
    apply h.not_ge
    apply ((card_le_card hs).trans card_biUnion_le).trans
    apply (sum_le_sum hu).trans_eq
    rw [sum_const,smul_eq_mul,card_range]
  obtain ⟨i,hi,hh⟩ := hl
  obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr (show m+1 ≤ (Y ∩ bucket n q i).card from hh)
  obtain ⟨hX,hc⟩ := mem_powersetCard.mp hx
  exact ⟨X,mem_biUnion.mpr ⟨i,hi,mem_powersetCard.mpr
    ⟨hX.trans inter_subset_right,hc⟩⟩,hX.trans inter_subset_left⟩

theorem long_cover (hq : 0 < q) (hw : Width (m+1) t H) (ht : t.choose 2 ≤ Q) :
    Solves H Q (q*m+1) j (count n (m+1) q) := by
  let A := listAnchors n (m+1) q ∩ layer (m+1) H
  have hA : A.card*1 ≤ count n (m+1) q := by
    rw [mul_one]
    exact (card_le_card inter_subset_left).trans (num_anchors _ _ _)
  apply Solves.more _ hA
  apply assemble A (fun X hx => (mem_filter.mp (mem_filter.mp (mem_inter.mp hx).2).1).2)
    (fun X hx => cover_full (hw X (mem_filter.mp (mem_inter.mp hx).2).2) j) ht
  intro Y hy hY _
  obtain ⟨X,hx,h⟩ := pigeonhole hq (show q*m < Y.card from hY)
  have hc : X.card = m+1 := by
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp he).2
  have hs : X ∈ layer (m+1) H := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,(edges_mono h).trans (mem_filter.mp hy).2⟩,hc⟩
  exact ⟨X,mem_inter.mpr ⟨hx,hs⟩,Or.inl h⟩

end
end Typical.Buckets
