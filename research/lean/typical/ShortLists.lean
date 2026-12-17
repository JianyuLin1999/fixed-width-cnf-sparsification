import RestrictedSieve
import AdaptiveAvoidance

/-!
# Protecting exceptional links by a bounded list of forbidden anchors
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}


def Listed (h K : ℕ) (T : ℝ) (A : Finset (Point n)) :=
  ∃ F : Finset (Point n), Survival.Uniform F h ∧ F.card ≤ K ∧
    ((Survival.avoids A F).card:ℝ) ≤ T

theorem base_list (A : Finset (Point n)) (ht : 0 ≤ T) : Listed 0 1 T A := by
  refine ⟨{∅},by intro E he;rw [mem_singleton.mp he,card_empty],by simp,?_⟩
  have he : Survival.avoids A {∅} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Y hy
    exact (mem_filter.mp hy).2 ∅ (mem_singleton_self _) (empty_subset _)
  rwa [he,card_empty,Nat.cast_zero]

theorem empty_list {h K : ℕ} (ht : 0 ≤ T) : Listed h K T (∅ : Finset (Point n)) :=
  ⟨∅,by intro _ he; simp at he,by simp,by simpa [Survival.avoids]⟩

def liftAt (v : Fin n) (F : Finset (Point n)) :=
  (F.filter fun E => v ∉ E).image (insert v)

theorem lift_size (v : Fin n) (F : Finset (Point n)) :
    (liftAt v F).card ≤ F.card := card_image_le.trans (card_filter_le _ _)

theorem lift_rank (hf : Survival.Uniform F h) (v : Fin n) :
    Survival.Uniform (liftAt v F) (h+1) := by
  intro E he
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hs,hv⟩ := mem_filter.mp hy
  rw [card_insert_of_notMem hv,hf _ hs]

theorem lift_through {Y : Point n} {v : Fin n}
    (hy : Y ∈ through (Survival.avoids A (liftAt v F)) {v}) :
    Y ∈ through A {v} ∧ Survival.Free F (Y \ {v}) := by
  obtain ⟨ha,hv⟩ := mem_filter.mp hy
  obtain ⟨ha,hf⟩ := mem_filter.mp ha
  refine ⟨mem_filter.mpr ⟨ha,hv⟩,?_⟩
  intro E he hs
  have hv' : v ∉ E := fun h => (mem_sdiff.mp (hs h)).2 (mem_singleton_self _)
  exact hf _ (mem_image.mpr ⟨E,mem_filter.mpr ⟨he,hv'⟩,rfl⟩)
    (insert_subset (singleton_subset_iff.mp hv) (hs.trans sdiff_subset))

theorem lift_bound (ht : 6 ≤ t) (hx : 0 ≤ x) (hxy : 4*x ≤ y)
    (hX : X ∈ layer i H) (hD : 0 ≤ D) (v : Fin n)
    (h : ∀ Z ∈ layer (i+1) H,
      Listed m K D (family H Z (R ∩ pairRow H {v}) (t-1) y)) :
    Listed (m+1) K D (through (family H X R t x) {v}) := by
  let S := family H X R t x
  by_cases hn : (through S {v}).Nonempty
  · obtain ⟨Y,hy⟩ := hn
    have hv := (cut ht (by decide : 1 ≤ 2) (card_singleton _) hx hxy hy).1
    obtain ⟨F,hf,hk,hb⟩ := h _ (grow_union hX hv)
    refine ⟨liftAt v F,lift_rank hf v,(lift_size _ _).trans hk,?_⟩
    apply le_trans _ hb
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun Z => Z \ {v})
    · intro Z hz
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
      obtain ⟨hz',hv'⟩ := mem_filter.mp h₁
      have hh := lift_through (A:=S) (F:=F) (Y:=Z) (v:=v)
        (mem_filter.mpr ⟨mem_filter.mpr ⟨hz',h₂⟩,hv'⟩)
      exact mem_filter.mpr ⟨(cut ht (by decide : 1 ≤ 2) (card_singleton _) hx hxy hh.1).2,hh.2⟩
    intro Z hz W hw he
    have hz' : ({v}:Point n) ⊆ Z := (mem_filter.mp (mem_filter.mp hz).1).2
    have hw' : ({v}:Point n) ⊆ W := (mem_filter.mp (mem_filter.mp hw).1).2
    change Z \ {v} = W \ {v} at he
    rw [← union_sdiff_of_subset hz',← union_sdiff_of_subset hw',he]
  change Listed _ _ _ (through S _)
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact empty_list hD

end
end Typical.Links
