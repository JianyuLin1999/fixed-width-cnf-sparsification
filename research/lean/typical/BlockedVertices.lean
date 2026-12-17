import Differences

/-!
# A nonzero difference forces a good set blocking at least one vertex per rank
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}


theorem restrict_diff (f : Point n → ℝ) {R : Point n} (hd : Disjoint R S)
    (hf : diff f (R ∪ S) ≠ 0) : ∃ T ⊆ R, diff (fun X => f (T ∪ X)) S ≠ 0 := by
  induction R using Finset.induction_on generalizing f with
  | empty => exact ⟨∅,Subset.rfl,by simpa using hf⟩
  | @insert v R hv ih =>
    obtain ⟨hv',hd⟩ := disjoint_insert_left.mp hd
    rw [insert_union,diff_insert _ (notMem_union.mpr ⟨hv,hv'⟩)] at hf
    by_cases h : diff f (R ∪ S) = 0
    · rw [h,sub_zero] at hf
      obtain ⟨T,ht,he⟩ := ih _ hd hf
      exact ⟨insert v T,insert_subset_insert _ ht,by simpa only [insert_union] using he⟩
    obtain ⟨T,ht,he⟩ := ih _ hd h
    exact ⟨T,ht.trans (subset_insert _ _),he⟩

theorem free_base (hf : diff (fun X => val F (C ∪ X)) S ≠ 0) : Free F C := by
  by_contra ha
  apply hf
  apply sum_eq_zero
  intro X _
  dsimp only [val]
  rw [flag_no (fun h : Free F (C ∪ X) => ha (h.mono subset_union_left)),mul_zero]

theorem free_extend (hc : Free F C) (h : C ⊆ X) :
    ∃ Y, C ⊆ Y ∧ Y ⊆ X ∧ Free F Y ∧ ∀ v ∈ X \ Y, ¬ Free F (insert v Y) := by
  let B := X.powerset.filter fun Y => C ⊆ Y ∧ Free F Y
  have hb : C ∈ B := mem_filter.mpr ⟨mem_powerset.mpr h,Subset.rfl,hc⟩
  obtain ⟨Y,hy,hm⟩ := exists_max_image B card ⟨C,hb⟩
  obtain ⟨hx,hc',hf⟩ := mem_filter.mp hy
  have hy' := mem_powerset.mp hx
  refine ⟨Y,hc',hy',hf,?_⟩
  intro v hv hv'
  obtain ⟨hvx,hvy⟩ := mem_sdiff.mp hv
  have := hm (insert v Y) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvx hy'),
    hc'.trans (subset_insert _ _),hv'⟩)
  rw [card_insert_of_notMem hvy] at this
  omega

/-- The fixed base is arbitrary. Every old blocked vertex stays blocked
as the base is enlarged. -/
theorem blocking (hr : Ranked h F) (hf : diff (fun X => val F (C ∪ X)) S ≠ 0) :
    ∃ Y, C ⊆ Y ∧ Y ⊆ C ∪ S ∧ Free F Y ∧
      ∃ P ⊆ S, S.card ≤ h*P.card ∧ ∀ v ∈ P, ¬Free F (insert v Y) := by
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    have hc := free_base hf
    by_cases hs : S = ∅
    · exact ⟨C,Subset.rfl,subset_union_left,hc,∅,empty_subset _,by simp [hs],by simp⟩
    have hn : ¬Free F (C ∪ S) := by
      intro h
      apply hf
      refine Eq.trans ?_ (diff_const (nonempty_iff_ne_empty.mpr hs))
      refine sum_congr rfl fun T ht => ?_
      dsimp only [val]
      rw [flag_yes (h.mono (union_subset_union Subset.rfl (mem_powerset.mp ht)))]
    unfold Free at hn
    push Not at hn
    obtain ⟨E,he,hes⟩ := hn
    let R := E \ C
    have hR : R ⊆ S := fun _ hv =>
      (mem_union.mp (hes (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    have hr' : R.Nonempty := sdiff_nonempty.mpr (hc E he)
    have hl : R.card ≤ h := (card_le_card sdiff_subset).trans (hr _ he).2
    have h' := hf
    rw [← union_sdiff_of_subset hR] at h'
    obtain ⟨T,ht,hT⟩ := restrict_diff _ disjoint_sdiff h'
    simp_rw [← union_assoc] at hT
    obtain ⟨Y,hy,hy',hf',P,hP,hp,hb⟩ := ih (S \ R) (sdiff_ssubset hR hr') hT
    have hy'' : Y ⊆ C ∪ S := by
      rw [union_assoc] at hy'
      exact hy'.trans (union_subset_union Subset.rfl (union_subset (ht.trans hR) sdiff_subset))
    obtain ⟨Z,hz,hz',hF,hb'⟩ := free_extend hf' hy''
    have hcz : C ⊆ Z := subset_union_left.trans (hy.trans hz)
    obtain ⟨v,hv⟩ := sdiff_nonempty.mpr (hF E he)
    have hvR : v ∈ R := mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
      fun h => (mem_sdiff.mp hv).2 (hcz h)⟩
    refine ⟨Z,hcz,hz',hF,insert v P,insert_subset (hR hvR) (hP.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem (show v ∉ P from fun h => (mem_sdiff.mp (hP h)).2 hvR),
        Nat.mul_succ]
      have := card_sdiff_add_card_eq_card hR
      omega
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hb' _ (mem_sdiff.mpr ⟨mem_union_right _ (hR hvR),(mem_sdiff.mp hv).2⟩)
    exact fun h => hb x hx (h.mono (insert_subset_insert _ hz))

end
end Typical.Survival
