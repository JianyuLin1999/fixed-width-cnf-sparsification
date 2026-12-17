import ProfileLaw

/-!
# Graph links without conditioning on the random neighborhood
-/
namespace Typical.Links
open Finset Extensions Signal Induced Face Blocks
open scoped Classical
noncomputable section
variable {n k i p t s : ℕ} {X Y U T : Point n} {H : Graph n 2} {v w : Fin n}

theorem pair_vertices (e : Edge n 2) :
    ∃ v w, v ≠ w ∧ e.val = {v,w} :=
  card_eq_two.mp (mem_powersetCard.mp e.property).2

theorem edge_inter (k : ℕ) (X Y : Point n) :
    edges n k (X ∩ Y) = edges n k X ∩ edges n k Y := by
  ext e
  simp [edges,subset_inter_iff]

theorem support_test (hk : 2 ≤ k) (X : Point n) : edges n k X ∈ tests n k := by
  have h := test_disjoint (n:=n) hk Xᶜ
  have he : edges n k X = (univ.filter fun e : Edge n k => Disjoint e.val Xᶜ) := by
    ext e
    simp [edges,disjoint_left,Finset.subset_iff]
  rwa [he]

theorem support_region (hk : 2 ≤ k) (X : Point n)
    {R : Graph n k} (hr : R ∈ regions n k s) :
    R ∩ edges n k X ∈ regions n k s := by
  rw [inter_comm]
  exact inter_region (support_test hk X) hr

theorem nexts_anti {k : ℕ} {G : Graph n k} (h : X ⊆ Y) : nexts G Y ⊆ nexts G X := by
  intro v hv
  obtain ⟨hv,he⟩ := mem_nexts.mp hv
  exact mem_nexts.mpr ⟨fun hx => hv (h hx),
    (fresh_mono h (by simpa using hv : Disjoint Y {v})).trans he⟩

theorem pair_subset_iff {a b : Fin n} {T : Point n} :
    ({a,b} : Point n) ⊆ T ↔ a ∈ T ∧ b ∈ T := by
  constructor
  · exact fun h => ⟨h (by simp),h (by simp)⟩
  · rintro ⟨h,h'⟩
    exact insert_subset h (singleton_subset_iff.mpr h')

theorem cross {e : Edge n 2} {v : Fin n} (h : e.val ⊆ X ∪ {v}) (h' : ¬e.val ⊆ X) :
    ∃ u ∈ X, e.val = {u,v} := by
  obtain ⟨u,w,huw,he⟩ := pair_vertices e
  rw [he,pair_subset_iff] at h h'
  obtain ⟨h₁,h₂⟩ := h
  simp only [mem_union,mem_singleton] at h₁ h₂
  rcases h₁ with h₁|rfl
  · exact ⟨u,h₁,by rw [he,h₂.resolve_left (fun h => h' ⟨h₁,h⟩)]⟩
  exact ⟨w,h₂.resolve_right (Ne.symm huw),he.trans (pair_comm _ _)⟩

theorem nexts_union (H : Graph n 2) (X Y : Point n) :
    nexts H (X ∪ Y) = nexts H X ∩ nexts H Y := by
  apply Subset.antisymm (subset_inter (nexts_anti subset_union_left)
    (nexts_anti subset_union_right))
  intro v hv
  obtain ⟨hx,hy⟩ := mem_inter.mp hv
  obtain ⟨hvx,hx⟩ := mem_nexts.mp hx
  obtain ⟨hvy,hy⟩ := mem_nexts.mp hy
  refine mem_nexts.mpr ⟨by simp [hvx,hvy],?_⟩
  intro e he
  obtain ⟨hu,ht⟩ := mem_fresh.mp he
  obtain ⟨u,hm,he⟩ := cross hu ht
  rcases mem_union.mp hm with h|h
  · exact hx (mem_fresh.mpr (by simp [he,pair_subset_iff,h,hvx]))
  exact hy (mem_fresh.mpr (by simp [he,pair_subset_iff,h,hvy]))

theorem grows_layer {k : ℕ} {G : Graph n k} (hk : 0 < k) (X : Point n) (p : ℕ) :
    grows G X p ⊆ layer p G := by
  rw [← grows_empty hk]
  exact grows_anti (empty_subset _)

theorem grows_sub {k : ℕ} {G : Graph n k} (hu : U ∈ grows G X p) :
    U ⊆ nexts G X := by
  intro v hv
  obtain ⟨_,hd,hf⟩ := mem_grows.mp hu
  refine mem_nexts.mpr ⟨disjoint_right.mp hd hv,?_⟩
  apply Subset.trans _ hf
  exact sdiff_subset_sdiff (edges_mono
    (union_subset_union Subset.rfl (singleton_subset_iff.mpr hv))) Subset.rfl

theorem grow_union {k : ℕ} {G : Graph n k} (hx : X ∈ layer i G) (hu : U ∈ grows G X p) :
    X ∪ U ∈ layer (i+p) G := by
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨hc,hd,hf⟩ := mem_grows.mp hu
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [card_union_of_disjoint hd,hs,hc]⟩
  intro e he
  by_cases h : e ∈ edges n k X
  · exact (mem_filter.mp hx).2 h
  exact hf (mem_sdiff.mpr ⟨he,h⟩)

theorem joins (hx : edges n 2 X ⊆ H) (hu : U ⊆ nexts H X) (hs : edges n 2 U ⊆ H) :
    edges n 2 (X ∪ U) ⊆ H := by
  intro e he
  have hf := (mem_filter.mp he).2
  obtain ⟨u,v,_,he⟩ := pair_vertices e
  rw [he,pair_subset_iff] at hf
  have ha {a b : Fin n} (h : e.val = {a,b}) (ha : a ∈ X) (hb : b ∈ U) : e ∈ H := by
    obtain ⟨hb',hv⟩ := mem_nexts.mp (hu hb)
    exact hv (mem_fresh.mpr (by simp [h,pair_subset_iff,ha,hb']))
  rcases mem_union.mp hf.1 with hu'|hu' <;> rcases mem_union.mp hf.2 with hv|hv
  · exact hx (mem_filter.mpr ⟨mem_univ _,by simp [he,pair_subset_iff,hu',hv]⟩)
  · exact ha he hu' hv
  · exact ha (he.trans (pair_comm _ _)) hv hu'
  exact hs (mem_filter.mpr ⟨mem_univ _,by simp [he,pair_subset_iff,hu',hv]⟩)

end
end Typical.Links
