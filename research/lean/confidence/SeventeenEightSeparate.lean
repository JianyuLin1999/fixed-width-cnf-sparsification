import SeventeenEightBudget

/-!
# The chosen six halves distinguish all eight labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

theorem OctAxes.four (d : OctAxes f Q K) (a : Octet W w f T Q) (hr : RowAt f Q R)
    (he : R.card = 4) : R ∈ K := by
  by_contra hn
  have hl (A : Finset I) (hs : A ⊆ Q) (hh : A.card = 4) (h : A ∉ K) : 4 ≤ octLoss K A := by
    have hz : octMiss K A = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun B hb => ?_
      obtain ⟨hb,hd⟩ := mem_filter.mp hb
      have hu := (d.half B hb).1.sub.1
      have hq := eq_of_subset_of_card_le (show A ⊆ Q \ B from
          fun _ hx => mem_sdiff.mpr ⟨hs hx,fun hy => disjoint_left.mp hd hy hx⟩)
        (by rw [card_sdiff_of_subset hu,(d.half B hb).2,hh,a.size])
      exact h (hq.symm ▸ d.opp B hb)
    simp [octLoss,hz,hh]
  let U (A : Finset I) := (living W f Q).filter fun v => omissions f Q v = A
  have hh : (Q \ R).card = 4 := by rw [card_sdiff_of_subset hr.sub.1,a.size,he]
  have hd : Disjoint (U R) (U (Q \ R)) := by
    refine disjoint_left.mpr fun _ hv hv' => ?_
    have hu := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2
    obtain ⟨j,hj⟩ := hr.ne
    exact (mem_sdiff.mp (hu ▸ hj : j ∈ Q \ R)).2 hj
  have ht := a.reserve_set d (U:=U R ∪ U (Q \ R)) (k:=4)
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      intro v hv
      rcases mem_union.mp hv with h|h
      · rw [(mem_filter.mp h).2]
        exact hl R hr.sub.1 he hn
      rw [(mem_filter.mp h).2]
      exact hl _ sdiff_subset hh (fun h => hn
        (Finset.sdiff_sdiff_eq_self hr.sub.1 ▸ d.opp _ h)))
  rw [mass,sum_union hd] at ht
  have hu : 1/2 < mass w (U R) := a.four_mass hr he
  have hv : 1/2 < mass w (U (Q \ R)) := a.four_mass (a.other_half hr he) hh
  unfold mass at hu hv
  push_cast at ht
  linarith only [hu,hv,ht]

theorem OctAxes.dist_loss (d : OctAxes f Q K) (a : Octet W w f T Q)
    (hf : ∀ i, f i ⊆ W) (hi : i ∈ Q) (hj : j ∈ Q)
    (he : ∀ A ∈ K, i ∈ A ↔ j ∈ A)
    (hv : u₀ ∈ f j \ f i) :
    u₀ ∈ living W f Q ∧ 2 ≤ octLoss K (omissions f Q u₀) := by
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  let S := omissions f Q u₀
  have hu : i ∈ S := mem_omissions.mpr ⟨hi,hv'⟩
  have hn : j ∉ S := fun h => (mem_omissions.mp h).2 hv
  have hr : RowAt f Q S := ⟨⟨filter_subset _ _,fun h => hn (h hj)⟩,⟨i,hu⟩,u₀,rfl⟩
  refine ⟨mem_filter.mpr ⟨?_,hr⟩,?_⟩
  · exact hf j hv
  have hm := a.small _ hr
  have ht := a.no_three hr
  have hs : S.card ≠ 4 := fun h => hn ((he S (d.four a hr h)).mp hu)
  have hh : octMiss K S ⊆ K.filter fun A => i ∉ A := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,fun h' => disjoint_left.mp (mem_filter.mp h).2 h' hu⟩
  have hb := (card_le_card hh).trans_eq (Sides.bought_three d.size d.half d.opp hi)
  change 2 ≤ octLoss K S
  unfold octLoss
  by_cases h : S.card ≤ 1
  · have := Nat.mul_le_mul hb h
    omega
  have hn' : (octMiss K S).card ≤ 2 := by
    by_contra! h'
    obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp (show 1 < (octMiss K S).card by omega)
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have ht (C) (hc : C ∈ K) (hd : Disjoint C S) : insert j S ⊆ Q \ C := by
      refine insert_subset (mem_sdiff.mpr ⟨hj,fun h => disjoint_left.mp hd ((he C hc).mpr h) hu⟩)
        (fun _ hk => mem_sdiff.mpr ⟨hr.sub.1 hk,fun h => disjoint_left.mp hd h hk⟩)
    have hne' : Q \ A ≠ Q \ B := by
      intro e
      apply hne
      rw [←Finset.sdiff_sdiff_eq_self (d.half _ ha).1.sub.1,e,
        Finset.sdiff_sdiff_eq_self (d.half _ hb).1.sub.1]
    have hm := d.half _ (d.opp _ ha)
    have hh := (card_le_card (subset_inter (ht _ ha ha') (ht _ hb hb'))).trans
      (a.two_inter hm.1 hm.2 (d.half _ (d.opp _ hb)).1 hne')
    rw [card_insert_of_notMem hn] at hh
    omega
  have := Nat.mul_le_mul hn' (show S.card ≤ 2 by omega)
  omega

theorem OctAxes.cube (d : OctAxes f Q K) (a : Octet W w f T Q)
    (hf : ∀ i, f i ⊆ W) : CubeSix Q K := by
  refine ⟨a.size,d.size,fun A h => ⟨(d.half A h).1.sub.1,(d.half A h).2⟩,d.opp,?_⟩
  intro i hi j hj hne
  by_contra! hn
  have he (A) (ha : A ∈ K) : i ∈ A ↔ j ∈ A := by
    refine ⟨hn A ha,fun h => ?_⟩
    by_contra ht
    exact (mem_sdiff.mp (hn _ (d.opp A ha) (mem_sdiff.mpr ⟨hi,ht⟩))).2 h
  have hu (v) (hv : v ∈ (f j \ f i) ∪ (f i \ f j)) :
      v ∈ living W f Q ∧ 2 ≤ octLoss K (omissions f Q v) := by
    rcases mem_union.mp hv with h|h
    · exact d.dist_loss a hf hi hj he h
    exact d.dist_loss a hf hj hi (fun A ha => (he A ha).symm) h
  have ht := a.reserve_set d (U:=(f j \ f i) ∪ (f i \ f j)) (k:=2)
    (fun _ h => (hu _ h).1) (fun _ h => (hu _ h).2)
  rw [mass,sum_union (show Disjoint (f j \ f i) (f i \ f j) from
    disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').1)] at ht
  push_cast at ht
  change (mass w (f j \ f i) + mass w (f i \ f j)) * 2 < 4 at ht
  linarith only [ht,a.sep i hi j hj hne,a.sep j hj i hi (Ne.symm hne)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
