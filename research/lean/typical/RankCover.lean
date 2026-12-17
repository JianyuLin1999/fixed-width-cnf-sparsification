import RankCost

/-!
# A sound two-record cover

The largest vertex present in the input chooses an anchor. If no
processed vertex occurs, a mask on the remaining prefix is used.
-/
namespace Typical.Ranks
open Finset Extensions Signal Induced Blocks Packing Filter Links Face Trials Tables FirstWindow
open scoped Classical Topology
noncomputable section
variable {n a b Q t j M : ℕ} {v w : Fin n} {Y : Point n} {H : Graph n 2}

def initial (n a : ℕ) := (univ : Point n).filter fun v => v.val < a

theorem initial_le (n a : ℕ) : (initial n a).card ≤ a := by
  apply le_trans _ (card_range a).le
  exact card_le_card_of_injOn Fin.val
    (fun _ h => mem_range.mpr (mem_filter.mp h).2) Fin.val_injective.injOn

theorem anchor_ok (H : Graph n 2) (v : Fin n) :
    reply (item H v) H ⊆ solutions (edges n 2) H := by
  apply sound
  · have he : edges n 2 {v} = ∅ := by rw [← card_eq_zero,edges_card]; simp
    rw [he]
    exact empty_subset _
  simpa only [zone,insert_eq_of_mem (mem_singleton_self _)] using
    (inter_subset_right : Iio v ∩ nexts H {v} ⊆ nexts H {v})

theorem chosen (hy : Y ∈ solutions (edges n 2) H)
    (hv : v ∈ Y) (h : ∀ u ∈ Y, u ≤ v) : Y ∈ reply (item H v) H := by
  apply accepts hy
  have hd : Y \ {v} ⊆ Iio v := by
    intro u hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    exact mem_Iio.mpr (lt_of_le_of_ne (h u hu) (fun e => hn (mem_singleton.mpr e)))
  rw [zone,insert_eq_of_mem (mem_singleton_self _)]
  exact subset_inter hd (remainder hy (Or.inl (singleton_subset_iff.mpr hv)))

theorem solve (hab : b ≤ n) (H : Graph n 2)
    (ht : t.choose 2 ≤ Q) (hc : Covers (initial n a) j t M)
    (hp : ∀ v w, (v,w) ∈ lineup n a b → (labels 2 (block H v w)).card ≤ Q) :
    Solves H Q 0 j (slots n a b + M) := by
  let F := fun p : Fin n × Fin n => table (block H p.1 p.2) H
  let A := (lineup n a b).image F
  obtain ⟨B,hB,hb,hcov⟩ := hc
  let G := fun U => reply (∅,U) H
  refine ⟨A ∪ B.image G,?_,?_,?_,?_⟩
  · intro W hw
    rcases mem_union.mp hw with h|h
    · obtain ⟨⟨v,w⟩,hm,rfl⟩ := mem_image.mp h
      exact table_mem _ _ (hp v w hm)
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    exact one_mem _ _ _ ((Nat.choose_le_choose _ (hb U hu).2).trans ht)
  · exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (lineup_size _ _ _)) (card_image_le.trans hB))
  · intro Y hy
    obtain ⟨W,hw,hy⟩ := mem_biUnion.mp hy
    rcases mem_union.mp hw with h|h
    · obtain ⟨⟨v,w⟩,_,rfl⟩ := mem_image.mp h
      exact union_subset (anchor_ok H v) (anchor_ok H w) hy
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    have hH : edges n 2 (Y \ ∅) ⊆ H := (mem_filter.mp hy).2.2
    exact mem_filter.mpr ⟨mem_univ _,by simpa using hH⟩
  intro Y hy _ hj
  by_cases h : Y ⊆ initial n a
  · obtain ⟨U,hu,hY⟩ := hcov _ h hj
    refine mem_biUnion.mpr ⟨G U,mem_union_right _ (mem_image_of_mem _ hu),?_⟩
    apply accepts hy
    simpa using hY
  obtain ⟨u,hu,hn⟩ := not_subset.mp h
  have h' : a ≤ u.val := le_of_not_gt (fun hh => hn (mem_filter.mpr ⟨mem_univ _,hh⟩))
  obtain ⟨v,hv,hmax⟩ := exists_max_image Y id ⟨u,hu⟩
  have hR := chosen hy hv hmax
  obtain ⟨p,hm,he⟩ := covers hab (h'.trans (Fin.le_def.mp (hmax _ hu)))
  refine mem_biUnion.mpr ⟨F p,mem_union_left _ (mem_image_of_mem _ hm),?_⟩
  rcases he with rfl|rfl
  · exact mem_union_left _ hR
  exact mem_union_right _ hR

end
end Typical.Ranks
