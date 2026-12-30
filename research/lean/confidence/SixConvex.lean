import SixAllSides

/-!
# Small traces are contained in a side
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

theorem paid (hr : a.row P R) (hi : i ∈ R) :
    a.z R = a.amt P (fun S => i ∉ S ∧ ¬Disjoint R S) := by
  have h : a.β P + a.z P = a.β P + a.x P R +
      a.amt P (fun S => i ∉ S ∧ ¬Disjoint R S) := by
    rw [a.total,a.total_omitted (hr.sub.1 hi),a.pool hr,amt,amt,amt,a.plus,a.plus]
    refine a.agree fun S _ => ?_
    by_cases d : Disjoint R S
    · simp [d,disjoint_left.mp d hi]
    by_cases h : i ∈ S <;> simp [d,h]
  linarith only [h,a.split hr.sub.1]

open Axes
namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem small_in (hr : a.row P R) (ht : R.card ≤ 4) :
    ∃ H ∈ a.sides P, R ⊆ H := by
  by_contra! hn
  have h (H) (hh : H ∈ a.sides P) : ¬Disjoint R H := by
    intro hd
    exact hn _ (c.wide.opp hh) (fun _ hi =>
      mem_sdiff.mpr ⟨hr.sub.1 hi,disjoint_left.mp hd hi⟩)
  have h₁ := a.price hr (b:=4) fun H hh hd => by
    by_contra! hm
    exact h _ (a.mem_sides.mpr ⟨hh,hm⟩) hd
  have h₂ : (14:ℝ) ≤ P.card := by exact_mod_cast c.low
  have h₃ : (R.card:ℝ) ≤ 4 := by exact_mod_cast ht
  push_cast at h₁
  have hz : a.z R < 2 := by linarith only [c.wide.price,a.split hr.sub.1,h₁,h₂,h₃]
  obtain ⟨i,hi⟩ := hr.ne
  let T := region P M (anti (word M i))
  have hin : Injective T := fun _ _ e => by
    by_contra h
    exact c.different h _ _ e
  have h₄ : 2 < ∑ d : Fin 4, a.u P (T d) := by
    have h' : ∑ _d : Fin 4, (1/2:ℝ) < ∑ d : Fin 4, a.u P (T d) :=
      sum_lt_sum_of_nonempty univ_nonempty fun d _ => c.heavy (c.region_mem _ d)
    norm_num at h'
    exact h'
  have h₅ : (∑ d : Fin 4, a.u P (T d)) ≤ a.z R := by
    rw [← sum_image (f:=a.u P) hin.injOn,a.class_sum,a.paid hr hi]
    apply a.inc
    intro S _ hs
    obtain ⟨d,_,rfl⟩ := mem_image.mp hs
    refine ⟨?_,h _ (c.region_mem _ d)⟩
    unfold T
    rw [c.opposite]
    exact fun ht => (mem_sdiff.mp ht).2 (Axes.locate (M:=M) (hr.sub.1 hi) _)
  linarith only [hz,h₄,h₅]

theorem extra_side (hh : H ∈ a.sides P) (he : 7 ≤ H.card)
    (hr : a.row P R) (ht : R.card ≤ 4) (hs : (H ∩ R).Nonempty) :
    ∃ B ∈ a.sides P, B ≠ H ∧ B ≠ P \ H ∧ H ∩ R ⊆ B := by
  have h := (a.mem_sides.mp hh).1
  have hl := a.trace hr h.sub.1 hs (fun t => by have := card_le_card t;omega)
  obtain ⟨F,hf,hsub⟩ : ∃ F ∈ a.faces H, H ∩ R ⊆ F := by
    by_cases hn : 3 ≤ (H ∩ R).card
    · exact ⟨_,a.mem_faces.mpr ⟨hl,hn⟩,Subset.rfl⟩
    obtain ⟨F,hf,_,_,_,ht,_⟩ := (c.wide.within hh he).small _ hl (by omega)
    exact ⟨F,hf,ht⟩
  obtain ⟨B,hb,hB⟩ := c.wide.induce hh he hf
  have ht' := (a.mem_faces.mp hf).1
  refine ⟨B,hb,?_,?_,hsub.trans (hB ▸ inter_subset_right)⟩
  · intro e
    rw [e,inter_self] at hB
    exact ht'.sub.2 hB.le
  intro e
  rw [e,disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right] at hB
  exact ht'.ne.ne_empty hB.symm

end Near

/-! ## Two neighbors of a point force the point itself -/

theorem turn_ne (w : Word) (d : Fin 4) : turn w d ≠ w := by
  intro h
  have ht := turn_here (w:=w) (d:=d)
  rw [h] at ht
  tauto

theorem turn_inj {w : Word} : Injective (turn w) := by
  intro d e h
  by_contra hne
  have ht := turn_here (w:=w) (d:=d)
  rw [h,turn_there hne] at ht
  tauto

open Axes
namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem local_between (hh : H ∈ a.sides P) (he : 7 ≤ H.card)
    (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (hne : j ≠ k)
    (ht : ∀ A ∈ a.sides P, j ∈ A → k ∈ A → i ∈ A)
    (hr : a.row P R) (hj' : j ∈ R) (hk' : k ∈ R) : i ∈ R := by
  by_contra hx
  have hv := (a.mem_sides.mp hh).1
  have hd := a.trace hr hv.sub.1 (show (H ∩ R).Nonempty from
    ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩) (fun h => hx (h hi))
  have h (F) (hf : F ∈ a.faces H) (hs : H ∩ R ⊆ F) : i ∈ F := by
    obtain ⟨A,ha,hA⟩ := c.wide.induce hh he hf
    rw [← hA] at hs ⊢
    exact mem_inter.mpr ⟨hi,ht A ha (mem_inter.mp (hs (mem_inter.mpr ⟨hj,hj'⟩))).2
      (mem_inter.mp (hs (mem_inter.mpr ⟨hk,hk'⟩))).2⟩
  by_cases h₃ : 3 ≤ (H ∩ R).card
  · exact hx (mem_inter.mp (h _ (a.mem_faces.mpr ⟨hd,h₃⟩) Subset.rfl)).2
  obtain ⟨F,hf,G,hg,hn,hs,hu⟩ := (c.wide.within hh he).small _ hd (by omega)
  have hs' := subset_inter hs hu
  have ht : ({i,j,k}:Finset I) ⊆ F ∩ G := insert_subset
    (mem_inter.mpr ⟨h F hf hs,h G hg hu⟩)
    (insert_subset (hs' (mem_inter.mpr ⟨hj,hj'⟩))
      (singleton_subset_iff.mpr (hs' (mem_inter.mpr ⟨hk,hk'⟩))))
  have hv' := a.meet_two (hv.sub.1.trans c.wide.ground)
    (by linarith only [a.below_seven c.wide.host hv])
    (a.mem_faces.mp hf).1 (a.mem_faces.mp hg).1 hn
  have hm := (card_le_card ht).trans hv'
  have hij : i ≠ j := fun e => hx (e ▸ hj')
  have hik : i ≠ k := fun e => hx (e ▸ hk')
  simp [hij,hik,hne] at hm

theorem between (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P)
    (hj' : word M j = turn (word M i) d) (hk' : word M k = turn (word M i) e)
    (hne : d ≠ e) (hr : a.row P R) (hjR : j ∈ R) (hkR : k ∈ R) : i ∈ R := by
  have h₁ : j ≠ k := fun t => hne (turn_inj (hj'.symm.trans (by rw [t,hk'])))
  have hold (A) (ha : A ∈ a.sides P) (h : j ∈ A) (h' : k ∈ A) : i ∈ A := by
    obtain ⟨l,rfl⟩ := c.through_side ha h
    rw [in_region hi,hj']
    by_cases ht : l = d
    · rw [in_region hk,hj',hk',turn_there (ht ▸ hne : l ≠ e)] at h'
      exact h'
    exact (turn_there ht).symm
  obtain ⟨f,g,hfg,h⟩ := card_eq_two.mp
    (show ((univ : Word) \ {d,e}).card = 2 by
      rw [card_sdiff_of_subset (subset_univ _),card_pair hne];decide)
  have sides (l) (hl : l ∈ ({f,g}:Word)) :
      ({i,j,k}:Finset I) ⊆ region P M (word M i) l := by
    rw [← h] at hl
    have ht := (mem_sdiff.mp hl).2
    simp only [mem_insert,mem_singleton,not_or] at ht
    exact insert_subset (Axes.locate hi _) (insert_subset
      ((in_region hj).mpr (hj' ▸ turn_there ht.1))
      (singleton_subset_iff.mpr ((in_region hk).mpr (hk' ▸ turn_there ht.2))))
  have hf := sides f (by simp)
  have hg := sides g (by simp)
  have h₃ : 3 ≤ (region P M (word M i) f ∩ region P M (word M i) g).card := by
    have h₂ := card_le_card (subset_inter hf hg)
    have hi' : i ≠ j := fun h => (turn_ne (word M i) d) (by rw [← hj',← h])
    have hi'' : i ≠ k := fun h => (turn_ne (word M i) e) (by rw [← hk',← h])
    simpa [hi',hi'',h₁] using h₂
  rcases c.common (c.region_mem _ f) (c.region_mem _ g) (c.different hfg _ _) h₃ with a|a
  · exact c.local_between (c.region_mem _ _) a (hf (by simp)) (hf (by simp)) (hf (by simp))
      h₁ hold hr hjR hkR
  exact c.local_between (c.region_mem _ _) a (hg (by simp)) (hg (by simp)) (hg (by simp))
    h₁ hold hr hjR hkR

end Near

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
