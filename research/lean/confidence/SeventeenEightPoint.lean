import SeventeenEightMass

/-!
# A label distinguished by the four-element traces
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}

theorem Octet.paid (a : Octet W w f T Q) (hi : i ∈ Q) {U : Finset V}
    (hs : U ⊆ f i \ core W f Q) : mass w U ≤ left W w f T Q := by
  refine (a.fam.mono hs).trans ?_
  have h : mass w (f i \ core W f Q) + mass w (core W f Q) ≤ T :=
    (sum_sdiff (core_in hi)).le.trans (a.fam.weight i)
  exact le_sub_iff_add_le.mpr h

/-- Choose a label minimizing the omitted mass of traces of size at
most two. It buys at least three times this mass in other small traces,
as well as a full four-element class. -/
theorem Octet.point (a : Octet W w f T Q) :
    ∃ i ∈ Q, ∀ j ∈ Q, i ≠ j →
      ∃ P, RowAt f Q P ∧ P.card = 4 ∧ i ∈ P ∧ j ∉ P := by
  let U := (Q.biUnion f).filter fun v =>
    (omissions f Q v).Nonempty ∧ (omissions f Q v).card ≤ 2
  obtain ⟨i,hi,hmin⟩ := exists_min_image Q (fun i => mass w (U \ f i))
    (card_pos.mp (by rw [a.size]; decide))
  have hsum : (Q.card:ℝ) * mass w (U \ f i) ≤ 2 * mass w U := by
    calc
      _ = ∑ _j ∈ Q, mass w (U \ f i) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ Q, mass w (U \ f j) := sum_le_sum hmin
      _ ≤ _ := by
        rw [incidences (Subset.rfl : Q ⊆ Q),mass,mul_sum]
        refine sum_le_sum fun v hv => ?_
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by
          exact_mod_cast (card_le_card inter_subset_right).trans (mem_filter.mp hv).2.2) (a.fam.pos v)
  rw [a.size] at hsum
  push_cast at hsum
  obtain ⟨P,hp,he,hn⟩ : ∃ P, RowAt f Q P ∧ P.card = 4 ∧ i ∉ P := by
    obtain ⟨P,hp,he⟩ := a.exists_four
    by_cases h : i ∈ P
    · exact ⟨Q \ P,a.other_half hp he,by rw [card_sdiff_of_subset hp.sub.1,a.size,he],
        fun hm => (mem_sdiff.mp hm).2 h⟩
    exact ⟨P,hp,he,h⟩
  let B := (living W f Q).filter fun v => omissions f Q v = P
  have hd : Disjoint (U ∩ f i) B := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    have hh := (mem_filter.mp (mem_inter.mp hv).1).2.2
    rw [(mem_filter.mp hv').2,he] at hh
    omega
  have hs : mass w ((U ∩ f i) ∪ B) ≤ left W w f T Q := by
    refine a.paid hi (union_subset ?_ (Sides.full_paid hp hi hn))
    intro v hv
    obtain ⟨hu,hv⟩ := mem_inter.mp hv
    obtain ⟨j,hj⟩ := (mem_filter.mp hu).2.1
    have hm := mem_omissions.mp hj
    exact mem_sdiff.mpr ⟨hv,fun h => hm.2 (core_in hm.1 h)⟩
  rw [mass,sum_union hd] at hs
  have hu : mass w (U \ f i) + mass w (U ∩ f i) = mass w U := by
    unfold mass
    rw [←sum_union (show Disjoint (U \ f i) (U ∩ f i) from
      disjoint_sdiff_self_right.symm.mono_right inter_subset_right),sdiff_union_inter]
  have hb : 1/2 < mass w B := a.four_mass hp he
  have hz : mass w (U \ f i) ≤ 1 := by
    change mass w (U ∩ f i) + mass w B ≤ _ at hs
    linarith only [hs,hb,hu,hsum,a.low]
  refine ⟨i,hi,?_⟩
  intro j hj he'
  by_contra! hh
  refine (a.sep j hj i hi (Ne.symm he')).not_ge ((a.fam.mono ?_).trans hz)
  intro v hv
  obtain ⟨hv,hvi⟩ := mem_sdiff.mp hv
  have ht : i ∈ omissions f Q v := mem_omissions.mpr ⟨hi,hvi⟩
  have hj' : j ∉ omissions f Q v := fun h => (mem_omissions.mp h).2 hv
  have hr : RowAt f Q (omissions f Q v) :=
    ⟨⟨filter_subset _ _,fun h => hj' (h hj)⟩,⟨i,ht⟩,v,rfl⟩
  have h₁ := a.no_three hr
  have h₂ := a.small _ hr
  have h₃ : (omissions f Q v).card ≠ 4 := fun h => hj' (hh _ hr h ht)
  exact mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨j,hj,hv⟩,⟨i,ht⟩,by omega⟩,hvi⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
