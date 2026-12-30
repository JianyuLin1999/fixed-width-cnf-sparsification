import SixSparse

/-!
# The graph of realized pairs is triangle-free
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

namespace Thin
variable {a : Six V I} (b : a.Thin H)

theorem exterior (hc : C.card = 3) (ht : ∀ i ∈ C, a.row H (C.erase i))
    (hj : j ∈ H \ C) : ∑ i ∈ C, a.u H {j,i} ≤ 3/2 * (a.β H - 1) := by
  have h (i) (hi : i ∈ C) : (∑ l ∈ C, a.u H {j,l}) - a.u H {j,i} ≤ a.β H - 1 := by
    rw [← sum_erase_eq_sub hi]
    exact a.avoid_star (ht i hi) (mem_sdiff.mp hj).1 fun h =>
      (mem_sdiff.mp hj).2 (mem_erase.mp h).2
  have hs := sum_le_sum h
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at hs
  push_cast at hs
  linarith only [hs]

include b

theorem triangle (hs : C ⊆ H) (hc : C.card = 3)
    (ht : ∀ i ∈ C, a.row H (C.erase i)) : False := by
  have h₁ (i) (hi : i ∈ C) :
      a.β H ≤ a.u H {i} + (a.β H - 1) + ∑ j ∈ H \ C, a.u H {i,j} := by
    have e : H.erase i = (C.erase i) ∪ (H \ C) := by
      ext j
      simp only [mem_erase,mem_union,mem_sdiff]
      by_cases h : j ∈ C
      · simp [h,hs h]
      simp [h,show j ≠ i from fun e => h (e.symm ▸ hi)]
    have d : Disjoint (C.erase i) (H \ C) := disjoint_sdiff_self_right.mono_left
      (erase_subset _ _)
    have h := b.vertex (hs hi)
    rw [e,sum_union d] at h
    linarith only [h,a.avoid_star (ht i hi) (hs hi) (notMem_erase _ _)]
  have h₂ := sum_le_sum h₁
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc,
    sum_comm (s:=C) (t:=H \ C)] at h₂
  have h₃ : ∑ j ∈ H \ C, ∑ i ∈ C, a.u H {i,j} ≤
      ∑ _j ∈ H \ C, (3/2 * (a.β H - 1)) := by
    refine sum_le_sum fun j hj => ?_
    simpa only [pair_comm] using exterior hc ht hj
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,b.size,hc] at h₃
  norm_num at h₂ h₃
  linarith only [h₂,h₃,b.points hs,b.low,b.upper]

theorem independent (hj : j ∈ a.links H i) (hk : k ∈ a.links H i)
    (he : j ≠ k) : ¬a.row H {j,k} := by
  obtain ⟨hj',hj,hij⟩ := a.mem_links.mp hj
  obtain ⟨hk',hk,hik⟩ := a.mem_links.mp hk
  have hi : i ∈ H := hij.sub.1 (by simp)
  intro hr
  apply b.triangle (C:={i,j,k})
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
    (by simp [hj'.symm,hk'.symm,he])
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with e|e|e <;> subst l
  · rw [erase_insert (by simp [Ne.symm hj',Ne.symm hk'])]
    exact hr
  · rw [erase_insert_of_ne (Ne.symm hj'),erase_insert (by simp [he])]
    exact hik
  · rw [erase_insert_of_ne (Ne.symm hk'),erase_insert_of_ne he,erase_singleton]
    exact hij

end Thin

/-! ## Four independent neighbors violate the singleton sum -/

theorem Thin.degree {a : Six V I} (b : a.Thin H) (i : I) :
    (a.links H i).card ≤ 3 := by
  by_contra! hn
  let D := a.links H i
  have hs : D ⊆ H := fun _ h => (a.mem_links.mp h).2.1
  have hc : D.card ≤ H.card := card_le_card hs
  have hd (j) (hj : j ∈ D) : a.links H j ⊆ H \ D := by
    intro k hk
    obtain ⟨he,hm,hr⟩ := a.mem_links.mp hk
    exact mem_sdiff.mpr ⟨hm,fun h => b.independent hj h he.symm hr⟩
  have h : (∑ _j ∈ D, (2 - a.β H)) ≤ ∑ j ∈ D, a.u H {j} := by
    refine sum_le_sum fun j hj => b.singleton (hs hj) ?_
    refine (card_le_card (hd j hj)).trans ?_
    rw [card_sdiff_of_subset hs,b.size]
    change 3 < D.card at hn
    omega
  rw [sum_const,nsmul_eq_mul] at h
  have h₄ : (4:ℝ) ≤ D.card := by exact_mod_cast hn
  have h₅ := mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ 2 - a.β H by linarith only [b.upper,b.low])
  linarith only [h₅,h,b.points hs,b.low]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
