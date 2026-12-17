import DecisionTree
import ContainerWeight

/-! Removing forbidden singleton vertices from every terminal cell. -/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Containers
variable {V : Type*} [Fintype V] [DecidableEq V]
  {B H : Graph V} {S I : Finset V} {p q β : ℝ} {r : ℕ}

def domain (B : Graph V) : Finset V := univ.filter fun v => ({v} : Finset V) ∉ B
def residual (B : Graph V) : Graph V := B.filter fun E => 2 ≤ E.card

lemma cell_reduction (hne : ∀ E ∈ B, E.Nonempty) (I : Finset V) :
    Legal B I ↔ I ⊆ domain B ∧ Legal (residual B) I := by
  constructor
  · intro h
    exact ⟨fun v hv => mem_filter.mpr ⟨mem_univ _,fun hh => h _ hh (singleton_subset_iff.mpr hv)⟩,
      fun _ he => h _ (mem_filter.mp he).1⟩
  rintro ⟨hi,hg⟩ E he hs
  by_cases h2 : 2 ≤ E.card
  · exact hg E (mem_filter.mpr ⟨he,h2⟩) hs
  have h1 := card_pos.mpr (hne E he)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show E.card = 1 by omega)
  exact (mem_filter.mp (hi (singleton_subset_iff.mp hs))).2 he

omit [Fintype V] [DecidableEq V] in
lemma residual_sub (B : Graph V) : residual B ⊆ B := filter_subset _ _

lemma residual_support (cert : Certificate B S p β) :
    ∀ E ∈ residual B, 2 ≤ E.card ∧ E ⊆ domain B \ S := by
  intro E he
  obtain ⟨hb,h2⟩ := mem_filter.mp he
  refine ⟨h2,?_⟩
  intro v hv
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
    fun hs => disjoint_left.mp (cert.fresh E hb) hs hv⟩
  intro hu
  have h := cert.antichain E hb {v} hu (singleton_subset_iff.mpr hv)
  rw [← h,card_singleton] at h2
  omega

lemma cert_domain (cert : Certificate B S p β) : S ⊆ domain B := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,fun he =>
    disjoint_left.mp (cert.fresh {v} he) hv (mem_singleton_self _)⟩

def Links (G : Graph V) (q β : ℝ) : Prop :=
  ∀ (A : Finset V) (d : ℕ), A.Nonempty → 0 < d →
    ((link G A d).card:ℝ) ≤ β * A.card / (2*q)^d

lemma cert_links (hq : 0 < q) (cert : Certificate B S (128*q) β) :
    Links (residual B) q β := by
  intro A d ha hd
  apply le_trans _ (local_bound hq cert.terminal hd ha)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro E he
  obtain ⟨hm,hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨residual_sub B hm,hr⟩

/-- Every original edge internal to the cell contains a residual edge.
The key point is that none of the residual edges touches the key. -/
lemma cover_cell (cert : Certificate B S p β)
    (sound : ∀ I, S ⊆ I → Legal B I → Legal H I) :
    ∀ E ∈ H, E ⊆ domain B → ∃ F ∈ residual B, F ⊆ E := by
  intro E he hd
  by_contra! bad
  have ht : Legal B (S ∪ E) := by
    rw [cell_reduction cert.nonempty]
    refine ⟨union_subset (cert_domain cert) hd, ?_⟩
    intro F hf hs
    apply bad F hf
    intro v hv
    exact (mem_union.mp (hs hv)).resolve_left (mem_sdiff.mp
      ((residual_support cert F hf).2 hv)).2
  exact sound _ subset_union_left ht _ he subset_union_right

/-- Local data of the exact container theorem, retaining the dependence
on the size of the removed set. -/
structure Leaf (H : Graph V) (r : ℕ) (q β : ℝ) (S C : Finset V) (G : Graph V) : Prop where
  inc : S ⊆ C
  cost : (S.card:ℝ) ≤ 256*q*Fintype.card V/β
  sharp : q < 1/256 → (S.card:ℝ) ≤ 256*q*(((C \ S).card:ℝ) +
    ((Fintype.card V:ℝ)-C.card)/β)
  tight : q < 1/256 → (S.card:ℝ) ≤ 128*q*((C.card:ℝ) +
    ((Fintype.card V:ℝ)-C.card)/β)
  edges : ∀ F ∈ G, 2 ≤ F.card ∧ F.card ≤ r ∧ F ⊆ C \ S
  antichain : ∀ E ∈ G, ∀ F ∈ G, F ⊆ E → F = E
  covers : ∀ E ∈ H, E ⊆ C → ∃ F ∈ G, F ⊆ E
  links : Links G q β
  strict : ∀ A : Finset V, A.Nonempty →
    (∑ E ∈ G with A ⊂ E, q^(E.card-A.card)) ≤ β * A.card
  weight : (∑ E ∈ G, q^E.card) ≤ β*q*((C \ S).card:ℝ)/2

def ExactContainers (H : Graph V) (r : ℕ) (q β : ℝ) : Prop :=
  ∃ (R : Plan V) (K : Graph V),
    (∀ I, (Legal H I ↔ ∃ S ∈ K, Cell R S I) ∧
      ∀ S ∈ K, ∀ T ∈ K, Cell R S I → Cell R T I → S = T) ∧
    ∀ S ∈ K, Leaf H r q β S (R.container S) (R.remainder S)

def reduce (A : Plan V) : Plan V where
  container T := domain (A.remainder T)
  remainder T := residual (A.remainder T)

lemma reduced_cell (a : Subtree r q β H ∅) (hS : S ∈ a.keys) (I : Finset V) :
    Cell (reduce a.plan) S I ↔ Cell a.plan S I := by
  have hc := (a.data _ hS).2.2
  simp only [Cell,reduce,a.full _ hS,subset_univ,true_and]
  rw [← cell_reduction hc.nonempty]

lemma reduced_partition (a : Subtree r q β H ∅) (I : Finset V) :
    (Legal H I ↔ ∃ S ∈ a.keys, Cell (reduce a.plan) S I) ∧
      ∀ S ∈ a.keys, ∀ T ∈ a.keys, Cell (reduce a.plan) S I →
        Cell (reduce a.plan) T I → S = T := by
  obtain ⟨part,unique⟩ := a.tree.partition I
  simp only [empty_subset, true_and] at part
  refine ⟨part.trans ?_,fun S hs T ht h h' => unique S hs T ht
    ((reduced_cell a hs I).mp h) ((reduced_cell a ht I).mp h')⟩
  exact exists_congr fun T => and_congr_right fun ht => (reduced_cell a ht I).symm

end Flagship.Containers
