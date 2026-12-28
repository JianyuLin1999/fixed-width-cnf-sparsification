import SeventeenAvoid

/-!
# An external label and the mass omitted on a triple
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace SixChoice

/-- A trace through an outside label has a missing point. Its unit demand
and the mass through that label are paid on disjoint sets of vertices. -/
theorem triple_omitted (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 3) :
    1 + (2 - extra W w f J Q) + left W w f T A ≤ mass w (living W f A) := by
  obtain ⟨k,hk,hn⟩ : ∃ k ∈ J \ Q, ¬through W f Q A k := by
    by_contra! h
    have hu := a.avoid_large ho ha he.ge
    rw [filter_true_of_mem h,card_sdiff_of_subset a.row.sub.1,a.n,a.size] at hu
    omega
  have ht := a.bad.fam.six_separated ho (a.bad.separated.sub a.row.sub.1) a.size.ge
  have ht' : 0 < 2 - extra W w f J Q := by linarith only [ht,a.gap]
  obtain ⟨j,hj⟩ := ha.ne
  have hd : (living W f A \ f k).Nonempty := by
    by_contra! h
    have h₀ := a.reach ho ha he.ge hk hn hj
    rw [h,empty_sdiff,mass,sum_empty] at h₀
    exact ht'.not_ge h₀
  obtain ⟨v,hv⟩ := hd
  obtain ⟨hv,hvk⟩ := mem_sdiff.mp hv
  have hr := (mem_filter.mp hv).2
  obtain ⟨i,hi,hiv⟩ := hr.some_out
  have h₁ := a.bad.fam.blocked (show through W f A (omissions f A v) k from ⟨v,hv,rfl,hvk⟩)
    (mem_sdiff.mpr ⟨hi,hiv⟩)
  let X := (pool W f A (omissions f A v) ∩ f k) \ f i
  let Y := (living W f A \ f k) \ f i
  have hu : X ⊆ living W f A \ f i := by
    intro u hu
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    have hm := (mem_inter.mp hu).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hm).1).1,
      (hr.neighbor hm).1⟩,hu'⟩
  have hs : Disjoint X Y := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (mem_sdiff.mp h').1).2 (mem_inter.mp (mem_sdiff.mp h).1).2
  have hh : mass w X + mass w Y ≤ mass w (living W f A \ f i) := by
    rw [mass,mass,←sum_union hs]
    exact a.bad.fam.mono (union_subset hu (sdiff_subset_sdiff sdiff_subset Subset.rfl))
  have h₂ : 2 - extra W w f J Q ≤ mass w Y := a.reach ho ha he.ge hk hn hi
  change 1 ≤ mass w X at h₁
  linarith only [h₁,h₂,hh,joint_omitted ho hi]

/-- The pair missing i, taken on the active ground of the triple. -/
def oppositePair (W : Finset V) (f : I → Finset V) (A : Finset I) (i : I) :=
  (living W f A).filter fun v => omissions f A v = A.erase i

/-- On a triple each active vertex is omitted once, with one further
omission if its trace is a pair. Only the upper bound is needed. -/
theorem triple_incidence (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (he : A.card = 3) :
    2 * mass w (living W f A) ≤ 3 * left W w f T A +
      ∑ i ∈ A, mass w (oppositePair W f A i) := by
  let L := living W f A
  have hh : (∑ i ∈ A, mass w (L \ f i)) = 3 * (mass w L - left W w f T A) := by
    have eq (i) (hi : i ∈ A) : mass w (L \ f i) = mass w L - left W w f T A :=
      eq_sub_of_add_eq (joint_omitted ho hi)
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,he]
    push_cast
    rfl
  have hu : (∑ i ∈ A, mass w (L \ f i)) ≤ mass w L +
      ∑ i ∈ A, mass w (oppositePair W f A i) := by
    rw [incidences (Subset.rfl : A ⊆ A)]
    simp only [oppositePair,mass,sum_filter]
    rw [sum_comm (s:=A),←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hr := (mem_filter.mp hv).2
    rw [inter_eq_right.mpr hr.sub.1]
    obtain ⟨i,hi,hni⟩ := hr.some_out
    have hs : omissions f A v ⊆ A.erase i :=
      fun _ hj => mem_erase.mpr ⟨fun h => hni (h ▸ hj),hr.sub.1 hj⟩
    have hc : (A.erase i).card = 2 := by rw [card_erase_of_mem hi,he]
    apply le_trans _ (add_le_add_right (single_le_sum
      (f:=fun j => if omissions f A v = A.erase j then w v else 0)
      (fun _ _ => ite_nonneg (a.pos _) le_rfl) hi) _)
    by_cases ht : 2 ≤ (omissions f A v).card
    · have hx := eq_of_subset_of_card_le hs (by omega)
      rw [if_pos hx,hx,hc]
      push_cast
      linarith
    have hx : (omissions f A v).card = 1 := by have := card_pos.mpr hr.ne; omega
    rw [if_neg (show omissions f A v ≠ A.erase i by intro ht;rw [ht] at hx;omega),hx]
    simp
  change 2 * mass w L ≤ _
  linarith only [hh,hu]

end SixChoice

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
