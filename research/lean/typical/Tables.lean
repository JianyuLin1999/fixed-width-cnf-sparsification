import GraphLower

/-!
# A shared dictionary of neighborhood tables

We include two records per piece. The two may coincide. An edge bit
appearing in both records is stored only once. Every descriptor is
chosen from a fixed finite alphabet, even when it is used adaptively.
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter
open scoped Classical Topology
noncomputable section
variable {n k Q : ℕ} {X Y A B : Point n} {H : Graph n k}

abbrev Record (n : ℕ) := Point n × Point n
abbrev Descriptor (n : ℕ) := Record n × Record n

def labels (k : ℕ) (T : Descriptor n) :=
  edges n k T.1.2 ∪ edges n k T.2.2

def reply (T : Record n) (H : Graph n k) : Finset (Point n) :=
  univ.filter fun Y => Y \ T.1 ⊆ T.2 ∧ edges n k (Y \ T.1) ⊆ H

def table (T : Descriptor n) (H : Graph n k) := reply T.1 H ∪ reply T.2 H

def dict (n k Q : ℕ) : Dictionary n :=
  (univ.filter fun T : Descriptor n => (labels k T).card ≤ Q).biUnion
    fun T => (labels k T).powerset.image (table T)

theorem reply_eq (T : Record n) {L : Graph n k} (hs : edges n k T.2 ⊆ L) :
    reply T (H ∩ L) = reply T H := by
  ext Y
  simp only [reply,mem_filter,mem_univ,true_and,subset_inter_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(edges_mono h.1).trans hs⟩⟩

theorem table_mem (T : Descriptor n) (H : Graph n k) (h : (labels k T).card ≤ Q) :
    table T H ∈ dict n k Q := by
  refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,h⟩,
    mem_image.mpr ⟨H ∩ labels k T,mem_powerset.mpr inter_subset_right,?_⟩⟩
  rw [table,reply_eq _ (show edges n k T.1.2 ⊆ labels k T from subset_union_left),
    reply_eq _ (show edges n k T.2.2 ⊆ labels k T from subset_union_right)]
  rfl

theorem one_mem (X A : Point n) (H : Graph n k) (h : A.card.choose k ≤ Q) :
    reply (X,A) H ∈ dict n k Q := by
  simpa only [table,union_idempotent] using
    table_mem ((X,A),(X,A)) H (Q:=Q) (by simpa [labels,edges_card] using h)

theorem count (n k Q : ℕ) : (dict n k Q).card ≤ 2^(4*n+Q) := by
  let S := univ.filter fun T : Descriptor n => (labels k T).card ≤ Q
  have hS : S.card ≤ 2^(4*n) := by
    apply (card_filter_le _ _).trans_eq
    rw [card_univ]
    simp only [Descriptor,Record,Point,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
    rw [show 4*n=n+n+(n+n) by omega,pow_add,pow_add]
  apply card_biUnion_le.trans
  have hh (T) (ht : T ∈ S) :
      ((labels k T).powerset.image (table T)).card ≤ 2^Q := by
    apply card_image_le.trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (mem_filter.mp ht).2
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ hS

theorem bits {k : ℕ} (hk : 2 ≤ k) (Q : ℕ → ℕ) {d ε : ℝ}
    (he : 0 < ε) (h : ∀ᶠ n : ℕ in atTop, (Q n:ℝ) ≤ (d+ε/2)*n.choose k) :
    ∀ᶠ n : ℕ in atTop, ((dict n k (Q n)).card:ℝ) ≤ (2:ℝ)^((d+ε)*n.choose k) := by
  filter_upwards [h,metadata_small hk (show 0 < ε/8 by positivity)] with n hh hn
  apply (Nat.cast_le (α:=ℝ) |>.mpr (count n k (Q n))).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem sound {G : Graph n 2} (hx : edges n 2 X ⊆ G) (ha : A ⊆ nexts G X) :
    reply (X,A) G ⊆ solutions (edges n 2) G := by
  intro Y hy
  obtain ⟨hu,hv⟩ := (mem_filter.mp hy).2
  have hs : Y ⊆ X ∪ (Y \ X) := by
    intro v hv
    by_cases h : v ∈ X
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hv,h⟩)
  exact mem_filter.mpr ⟨mem_univ _,(edges_mono hs).trans (joins hx (hu.trans ha) hv)⟩

theorem accepts (hy : Y ∈ solutions (edges n k) H) (h : Y \ X ⊆ A) :
    Y ∈ reply (X,A) H :=
  mem_filter.mpr ⟨mem_univ _,h,(edges_mono sdiff_subset).trans (mem_filter.mp hy).2⟩

end
end Typical.Tables
