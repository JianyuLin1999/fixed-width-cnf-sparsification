import SixJoint
import SixDegree

/-!
# An exterior obstruction on a sparse six-set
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
include b

theorem good (X : I → Finset I) (hx : ∀ j ∈ H, a.row a.J (X j) ∧ carry H k j (X j))
    (hi : i ∈ H) (hm : (missed H X i).card ≤ 1) (hy : a.z H - 3 < a.joint H k i) :
    a.z H - 2 * a.β H < a.u H {i} := by
  let D := a.links H i
  let F := missed H X i
  have hu (A : Finset I) : A.card ≤ (A \ F).card + 1 := by
    have ht := card_le_card (inter_subset_right : A ∩ F ⊆ F)
    have he := card_sdiff_add_card_inter A F
    change F.card ≤ 1 at hm
    omega
  have hf (j) (hj : j ∈ H) (hne : j ≠ i) (ht : j ∉ F) : i ∉ X j :=
    fun h => ht (mem_filter.mpr ⟨hj,hne,h⟩)
  by_cases hd : D.card ≤ 2
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (H.erase i \ F).card by
      have h := hu (H.erase i)
      rw [card_erase_of_mem hi,b.size] at h
      omega)
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    obtain ⟨hr,hc⟩ := hx j hj
    have h := a.joint_one b.sub hi hr hc.1 ⟨j,mem_inter.mpr ⟨hj,hc.2.1⟩⟩ (hf j hj hne hj')
    linarith only [hy,h,b.singleton hi hd]
  obtain ⟨j,hj,l,hl,hne⟩ := one_lt_card.mp (show 1 < (D \ F).card by
    have := hu D
    omega)
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
  obtain ⟨he,hjH,hr⟩ := a.mem_links.mp hj
  obtain ⟨he',hlH,hr'⟩ := a.mem_links.mp hl
  obtain ⟨hrX,hjX⟩ := hx j hjH
  obtain ⟨hrY,hlY⟩ := hx l hlH
  have h := a.joint_two b.sub hi hjH hlH hne hrX hjX.1 hjX.2.1 (hf j hjH he hj')
    hrY hlY.1 hlY.2.1 (hf l hlH he' hl') hr hr'
  have h₃ : D.card ≤ 3 := b.degree i
  have hl' : l ∈ D.erase j := mem_erase.mpr ⟨hne.symm,hl⟩
  obtain ⟨p,hp⟩ := card_eq_one.mp (show ((D.erase j).erase l).card = 1 by
    rw [card_erase_of_mem hl',card_erase_of_mem hj];omega)
  have hp' : p ∈ (D.erase j).erase l := by simp [hp]
  obtain ⟨hp₁,hp₂,_⟩ := a.mem_links.mp (mem_erase.mp (mem_erase.mp hp').2).2
  have hv := b.neighbors hi
  change _ + ∑ j ∈ D, _ = _ at hv
  rw [← add_sum_erase _ _ hj,← add_sum_erase _ _ hl',hp,sum_singleton] at hv
  linarith only [hv,h,hy,a.pair_cap b.sub hi hp₂ hp₁.symm]

theorem obstruction (k : I) (h : ∀ i ∈ H, a.z H - 3 < a.joint H k i) : False := by
  have hz := a.strict b.sub b.size.ge
  let : Nonempty I := ⟨k⟩
  choose! X hx using fun j (hj : j ∈ H) =>
    a.realize (show 0 < a.amt a.J (carry H k j) by
      change 0 < a.joint H k j
      linarith only [hz,h j hj])
  obtain ⟨i,hi,j,hj,he,h₁,h₂⟩ := a.two_sites b X hx
  have hu := b.points (insert_subset hi (singleton_subset_iff.mpr hj))
  rw [sum_pair he] at hu
  linarith only [hu,b.good X hx hi h₁ (h i hi),b.good X hx hj h₂ (h j hj)]

end Thin

/-! ## Choosing a label outside all realizations of a large trace -/

theorem extension_hull (hp : a.row a.J P) (he : 9 ≤ P.card)
    (hh : a.row P H) (hn : 5 ≤ H.card) :
    ∃ X, a.row a.J X ∧ P ∩ X = H ∧ ∀ R, a.row a.J R → H ⊆ R → R ⊆ P ∪ X := by
  have h : ∃ X, a.row a.J X ∧ P ∩ X = H ∧
      ∀ R, a.row a.J R → P ∩ R = H → R ⊆ P ∪ X := by
    by_cases ht : ∃ X, a.row a.J X ∧ P ∩ X = H ∧ ¬X ⊆ P
    · obtain ⟨X,hx,e,n⟩ := ht
      refine ⟨X,hx,e,fun R hr he' => ?_⟩
      rcases a.alternatives hp hh hn hx e n hr he' with e'|e'
      · rw [e'];exact hh.sub.1.trans subset_union_left
      rw [e'];exact subset_union_right
    obtain ⟨X,hx,e⟩ := a.lift hp.sub.1 hh
    refine ⟨X,hx,e,fun R hr hR => ?_⟩
    have hs : R ⊆ P := by
      by_contra hn
      exact ht ⟨R,hr,hR,hn⟩
    exact hs.trans subset_union_left
  obtain ⟨X,hx,he',hu⟩ := h
  refine ⟨X,hx,he',fun R hr hs => ?_⟩
  by_cases ht : P = R
  · rw [← ht];exact subset_union_left
  exact hu R hr (a.local_bound hp hh hr ht he (by rw [inter_eq_left.mpr hs];exact hn))

theorem avoid_all (hm : a.bounded 12) (hp : a.row a.J P) (he : 9 ≤ P.card)
    (hh : a.row P H) (hn : 5 ≤ H.card) (hq : a.row a.J Q) :
    ∃ k ∈ a.J, k ∉ P ∧ k ∉ Q ∧ ∀ R, a.row a.J R → k ∈ R → ¬H ⊆ R := by
  obtain ⟨X,hx,ht,hs⟩ := a.extension_hull hp he hh hn
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := a.exterior (P:=P) (Q:=Q) (X:=X) (by
    have := hm _ hp
    have := hm _ hq
    have := hm _ hx
    rw [ht]
    omega)
  exact ⟨k,hk,h₁,h₂,fun R hr hkr h => (mem_union.mp (hs R hr h hkr)).elim h₁ h₃⟩

theorem joint_lower (hx : a.row a.J X) (hs : H ⊆ a.J) (hd : Disjoint H X)
    (hk : k ∈ a.J) (hk' : k ∉ X) (hi : i ∈ H)
    (ht : ∀ R, a.row a.J R → Disjoint X R → k ∈ R → ¬H ⊆ R) :
    2 ≤ a.x a.J X + a.joint H k i := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  refine (add_le_add (a.at_point hx hk hk') (a.at_point hx (hs hi)
    (disjoint_left.mp hd hi))).trans ?_
  rw [a.pool hx,joint,amt,amt,amt,amt,a.plus,a.plus]
  refine a.less fun R hr => ?_
  by_cases d : Disjoint X R
  · by_cases h : k ∈ R
    · simp [h,d,carry,ht _ hr d h]
    simp [h,d,carry,mark_le]
  simp [d,mark_nn]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
