import SixSparse

/-!
# Two points missed by enough selected witnesses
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

def carry (H : Finset I) (k i : I) (R : Finset I) : Prop :=
  k ∈ R ∧ i ∈ R ∧ ¬H ⊆ R

def joint (H : Finset I) (k i : I) := a.amt a.J (carry H k i)

theorem realize {p : Finset I → Prop} (h : 0 < a.amt A p) :
    ∃ R, a.row A R ∧ p R := by
  by_contra! hn
  exact (ne_of_gt h) (a.empty_weight _ hn)

theorem trace_at (hs : H ⊆ a.J) (hi : i ∈ H) (hr : a.row a.J R) (hc : carry H k i R) :
    a.row H (H ∩ R) := a.trace hr hs ⟨i,mem_inter.mpr ⟨hi,hc.2.1⟩⟩ hc.2.2

def missed (H : Finset I) (X : I → Finset I) (i : I) :=
  H.filter fun j => j ≠ i ∧ i ∈ X j

theorem two_sites (b : a.Thin H) (X : I → Finset I)
    (hx : ∀ j ∈ H, a.row a.J (X j) ∧ carry H k j (X j)) :
    ∃ i ∈ H, ∃ j ∈ H, i ≠ j ∧ (missed H X i).card ≤ 1 ∧ (missed H X j).card ≤ 1 := by
  let D := H.filter fun i => 1 < (missed H X i).card
  have hd : (D : Set I).PairwiseDisjoint (missed H X) := by
    intro i hi j hj hn
    refine disjoint_left.mpr fun l h₁ h₂ => ?_
    obtain ⟨hl,hli,hix⟩ := mem_filter.mp h₁
    obtain ⟨_,hlj,hjx⟩ := mem_filter.mp h₂
    obtain ⟨hr,hc⟩ := hx l hl
    have h := b.small _ (a.trace_at b.sub hl hr hc)
    have ht : ({l,i,j} : Finset I) ⊆ H ∩ X l :=
      insert_subset (mem_inter.mpr ⟨hl,hc.2.1⟩)
        (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hi).1,hix⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hj).1,hjx⟩)))
    have hu := (card_le_card ht).trans h
    simp [hli,hlj,hn] at hu
  have hu : D.biUnion (missed H X) ⊆ H := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hn := card_le_card hu
  rw [card_biUnion hd,b.size] at hn
  have h : ∑ _i ∈ D, (2:ℕ) ≤ 6 :=
    (sum_le_sum fun _ h => (mem_filter.mp h).2).trans hn
  rw [sum_const,smul_eq_mul] at h
  have hs : D ⊆ H := filter_subset _ _
  have hl : 1 < (H \ D).card := by rw [card_sdiff_of_subset hs,b.size];omega
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hl
  have h' (i) (hi : i ∈ H \ D) : i ∈ H ∧ (missed H X i).card ≤ 1 := by
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact ⟨hi,le_of_not_gt fun h => hi' (mem_filter.mpr ⟨hi,h⟩)⟩
  exact ⟨i,(h' i hi).1,j,(h' j hj).1,hne,(h' i hi).2,(h' j hj).2⟩

/-! ## Paying two exterior demands without double counting -/

def atProper (H : Finset I) (i : I) (R : Finset I) : Prop := i ∈ R ∧ ¬H ⊆ R

theorem beta_prop (hs : H ⊆ a.J) (hi : i ∈ H) :
    a.β H = a.amt a.J (atProper H i) := by
  have h := a.beta_split hs ⟨i,hi⟩
  rw [a.total_omitted (hs hi)] at h
  rw [eq_sub_of_add_eq h.symm,amt,amt,a.minus]
  refine a.agree fun R _ => ?_
  by_cases t : H ⊆ R
  · simp [atProper,t,t hi]
  simp [atProper,t]

theorem joint_one (hs : H ⊆ a.J) (hi : i ∈ H) (hr : a.row a.J R) (hk : k ∈ R)
    (h : (H ∩ R).Nonempty) (hn : i ∉ R) :
    1 + a.joint H k i ≤ a.β H := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨hj,hjr⟩ := mem_inter.mp hj
  refine (add_le_add (a.at_point hr (hs hi) hn) (le_refl _)).trans ?_
  rw [a.beta_prop hs hi,joint,amt,amt,amt,a.plus]
  refine a.less fun S _ => ?_
  by_cases hd : Disjoint R S
  · have hk' := disjoint_left.mp hd hk
    have hm : ¬H ⊆ S := fun h => disjoint_left.mp hd hjr (h hj)
    simp [hd,carry,hk',atProper,hm]
  rw [no (show ¬(Disjoint R S ∧ i ∈ S) from fun h => hd h.1),zero_add]
  by_cases ht : carry H k i S
  · simp [ht,atProper,ht.2.1,ht.2.2]
  simp [ht,mark_nn]

theorem joint_two (hs : H ⊆ a.J) (hi : i ∈ H) (hj : j ∈ H) (hl : p ∈ H)
    (hne : j ≠ p) (hx : a.row a.J X) (hk : k ∈ X) (hx' : j ∈ X) (hn : i ∉ X)
    (hy : a.row a.J Y) (hk' : k ∈ Y) (hy' : p ∈ Y) (hm : i ∉ Y)
    (hu : a.row H {i,j}) (hv : a.row H {i,p}) :
    1 + 1 + a.joint H k i + a.u H {i,j} + a.u H {i,p} ≤ a.β H + a.β H := by
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (a.at_point hx (hs hi) hn) (a.at_point hy (hs hi) hm))
    (le_refl _)) (le_refl _)) (le_refl _)).trans ?_
  rw [a.beta_prop hs hi,joint,a.trace_u hs hu,a.trace_u hs hv]
  unfold amt
  rw [a.plus,a.plus,a.plus,a.plus,a.plus]
  refine a.less fun R _ => ?_
  have t₁ (h : H ∩ R = {i,j}) : atProper H i R ∧ ¬Disjoint X R := by
    have h₁ : i ∈ H ∩ R := by simp [h]
    have h₂ : j ∈ H ∩ R := by simp [h]
    exact ⟨⟨(mem_inter.mp h₁).2,fun t => hu.sub.2 (h ▸ (inter_eq_left.mpr t).ge)⟩,
      fun d => disjoint_left.mp d hx' (mem_inter.mp h₂).2⟩
  have t₂ (h : H ∩ R = {i,p}) : atProper H i R ∧ ¬Disjoint Y R := by
    have h₁ : i ∈ H ∩ R := by simp [h]
    have h₂ : p ∈ H ∩ R := by simp [h]
    exact ⟨⟨(mem_inter.mp h₁).2,fun t => hv.sub.2 (h ▸ (inter_eq_left.mpr t).ge)⟩,
      fun d => disjoint_left.mp d hy' (mem_inter.mp h₂).2⟩
  have t₃ (h : Disjoint X R) : ¬H ⊆ R := fun t => disjoint_left.mp h hx' (t hj)
  have t₄ (h : Disjoint Y R) : ¬H ⊆ R := fun t => disjoint_left.mp h hy' (t hl)
  by_cases c : carry H k i R
  · have d : ¬Disjoint X R := fun t => disjoint_left.mp t hk c.1
    have e : ¬Disjoint Y R := fun t => disjoint_left.mp t hk' c.1
    have f : atProper H i R := c.2
    by_cases h : H ∩ R = {i,j}
    · have ht : H ∩ R ≠ {i,p} := by
        intro h'
        have t : j ∈ ({i,p} : Finset I) := by rw [← h',h];simp
        have hj' : j ≠ i := fun e => hn (e ▸ hx')
        simp [hne,hj'] at t
      simp [c,d,e,f,h,show ({i,j}:Finset I) ≠ {i,p} from h ▸ ht]
    simp [c,d,e,f,h,mark_le]
  have h₁ : mark (Disjoint X R ∧ i ∈ R) + mark (H ∩ R = {i,j}) ≤
      mark (atProper H i R) := by
    by_cases h : H ∩ R = {i,j}
    · simp [h,(t₁ h).1,(t₁ h).2]
    by_cases d : Disjoint X R <;> simp [h,d,atProper,mark_nn,t₃]
  have h₂ : mark (Disjoint Y R ∧ i ∈ R) + mark (H ∩ R = {i,p}) ≤
      mark (atProper H i R) := by
    by_cases h : H ∩ R = {i,p}
    · simp [h,(t₂ h).1,(t₂ h).2]
    by_cases d : Disjoint Y R <;> simp [h,d,atProper,mark_nn,t₄]
  rw [no c]
  linarith only [h₁,h₂]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
