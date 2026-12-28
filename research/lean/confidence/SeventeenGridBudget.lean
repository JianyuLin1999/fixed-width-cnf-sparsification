import SeventeenGridMass

/-!
# A restriction of price less than nineteen sixths gives a pair budget
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

theorem link_two (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : ∀ v ∈ U, (omissions f Q v).card ≤ 2) :
    Disjoint ((U \ f i) \ f j) ((U \ f i) \ f k) := by
  refine disjoint_left.mpr fun v hv hx => ?_
  obtain ⟨hv,hj'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hi'⟩ := mem_sdiff.mp hv
  exact (hs v hv).not_gt (two_lt_card.mpr ⟨i,mem_omissions.mpr ⟨hi,hi'⟩,
    j,mem_omissions.mpr ⟨hj,hj'⟩,k,mem_omissions.mpr ⟨hk,(mem_sdiff.mp hx).2⟩,
    hij,hik,hjk⟩)

theorem link_present (hi : i ∈ Q) (hj : j ∈ Q)
    (hs : ∀ S, RowAt f Q S → S.card ≤ 2)
    (hn : link w (living W f Q) f i j ≠ 0) :
    i ≠ j ∧ RowAt f Q {i,j} := by
  have he : i ≠ j := fun h => hn (by subst j; exact link_zero _ _ _ _)
  rw [link,if_neg he] at hn
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show
      ((living W f Q \ f i) \ f j) ≠ ∅ from fun e => hn (by rw [e];simp [mass]))
  obtain ⟨hv,hj'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hi'⟩ := mem_sdiff.mp hv
  have hr := (mem_filter.mp hv).2
  have ht : ({i,j} : Finset I) ⊆ omissions f Q v := insert_subset (mem_omissions.mpr ⟨hi,hi'⟩)
    (singleton_subset_iff.mpr (mem_omissions.mpr ⟨hj,hj'⟩))
  rw [eq_of_subset_of_card_le ht (by rw [card_pair he];exact hs _ hr)]
  exact ⟨he,hr⟩

theorem link_edge (h : Family W w f T) (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q)
    (hki : k ≠ i) (hkj : k ≠ j)
    (hs : ∀ S, RowAt f Q S → S.card ≤ 2)
    (hn : link w (living W f Q) f i j ≠ 0) :
    link w (living W f Q) f k i + link w (living W f Q) f k j ≤
      mass w (living W f Q \ f k) - 1 := by
  obtain ⟨hne,hr⟩ := link_present hi hj hs hn
  have hd := link_two (U:=living W f Q) hk hi hj hki hkj hne
    fun _ hv => hs _ (mem_filter.mp hv).2
  let U := living W f Q \ f k
  let R := U \ f i ∪ U \ f j
  have hh : Disjoint R (core W f {i,j} \ f k) := by
    refine disjoint_left.mpr fun v hv h' => ?_
    have hc := (mem_sdiff.mp h').1
    rcases mem_union.mp hv with ha|ha
    · exact (mem_sdiff.mp ha).2 (core_in (by simp : i ∈ ({i,j} : Finset I)) hc)
    exact (mem_sdiff.mp ha).2 (core_in (by simp : j ∈ ({i,j} : Finset I)) hc)
  have he : R ∪ (core W f {i,j} \ f k) ⊆ U := by
    refine union_subset (union_subset sdiff_subset sdiff_subset) ?_
    rw [←pool_charge hk]
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,
      (hr.neighbor hv).1⟩,hn⟩
  have hx := h.mono he
  rw [mass,sum_union hh] at hx
  rw [link,link,if_neg hki,if_neg hkj,le_sub_iff_add_le]
  refine le_trans (add_le_add (le_refl _) (h.charge hr hk (by simp [hki,hkj]))) ?_
  rw [mass,mass,←sum_union hd]
  exact hx

theorem link_budget (h : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (he : Q.card = 6) (hs : ∀ S, RowAt f Q S → S.card ≤ 2)
    (hd : Separated w f Q) (hz : left W w f T Q < 19/6)
    (hb : ∀ i ∈ Q, mass w (living W f Q \ f i) = β)
    (hm : mass w (living W f Q) = β + left W w f T Q) :
    Budget Q (link w (living W f Q) f) (β-1) := by
  have hd' (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) (hn : i ≠ j) :
      link w (living W f Q) f i j + 1 < β := by
    rw [link,if_neg hn,←hb i hi]
    refine lt_of_lt_of_le (add_lt_add_right (hd j hj i hi hn.symm) _) ?_
    have hh : Disjoint ((living W f Q \ f i) \ f j) (f j \ f i) :=
      disjoint_left.mpr fun _ hv hx => (mem_sdiff.mp hv).2 (mem_sdiff.mp hx).1
    rw [mass,mass,←sum_union hh]
    exact h.mono (union_subset sdiff_subset fun _ hv =>
      mem_sdiff.mpr ⟨trace_sub ho hj hi hv,(mem_sdiff.mp hv).2⟩)
  have hn : 0 ≤ β-1 := by
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < Q.card by omega)
    rw [←hb i hi]
    exact sub_nonneg.mpr (le_trans (hd j hj i hi hij.symm).le
      (h.mono fun _ hv => mem_sdiff.mpr ⟨trace_sub ho hj hi hv,(mem_sdiff.mp hv).2⟩))
  refine ⟨he,hn,link_symm _ _ _,link_zero _ _ _,?_,?_,?_⟩
  · intro i hi j hj
    by_cases he : i = j
    · subst j; rwa [link_zero]
    linarith only [hd' i hi j hj he]
  · intro i hi j hj hn k hk hki hkj
    rw [←hb k hk]
    exact link_edge h hi hj hk hki hkj hs hn
  obtain ⟨ha,hu⟩ := link_total (U:=living W f Q) h he (fun v hv => ⟨card_pos.mpr (mem_filter.mp hv).2.ne,
    hs _ (mem_filter.mp hv).2⟩) hb
  linarith! only [ha,hu,hm,hz]

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
