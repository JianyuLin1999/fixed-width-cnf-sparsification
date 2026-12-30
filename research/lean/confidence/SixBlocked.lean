import SixGrowth

/-!
# An unextended side and a missing origin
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

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem unmarked (d : Fin 4) :
    ∃ p : Prop, ¬a.marked P k (if p then M d else P \ M d) ∧
      (¬a.openSide P k (if p then M d else P \ M d) →
        ¬a.openSide P k (if p then P \ M d else M d)) := by
  by_cases h : a.openSide P k (M d)
  · exact ⟨True,by simp [h,h.2]⟩
  by_cases h' : a.openSide P k (P \ M d)
  · exact ⟨False,by simp [h',h'.2]⟩
  by_cases ht : a.marked P k (M d)
  · exact ⟨False,by simp [b.no_opposite (b.mem d) ht,h]⟩
  exact ⟨True,by simp [ht,h']⟩

theorem blocked : ∃ o : Word, ∃ d, ¬a.extendsSide P (region P M o d) ∧
    a.marked P k (P \ region P M o d) ∧
    (∀ e, e ≠ d → a.openSide P k (region P M o e)) ∧ (∅:Word) ∈ lost P M o := by
  choose f hf using b.unmarked
  let o : Word := univ.filter f
  have h (d) : ¬a.marked P k (region P M o d) ∧
      (¬a.openSide P k (region P M o d) → ¬a.openSide P k (P \ region P M o d)) := by
    by_cases ht : f d <;>
      simpa [o,region,ht,Finset.sdiff_sdiff_eq_self (b.sub d)] using hf d
  obtain ⟨d,hn⟩ := not_forall.mp (b.open_origin o)
  have hh := b.region_mem o d
  have hs : ¬a.extendsSide P (region P M o d) := fun t => hn ⟨t,(h d).1⟩
  have h₁ : a.marked P k (P \ region P M o d) := by
    by_contra ht
    have h₂ : ¬a.extendsSide P (P \ region P M o d) := fun t => (h d).2 hn ⟨t,ht⟩
    have e := b.single hh (b.wide.opp hh) hs h₂
    obtain ⟨i,hi⟩ := (b.region_row o d).ne
    have hi' : i ∈ P \ region P M o d := by rw [← e];exact hi
    exact (mem_sdiff.mp hi').2 hi
  have ho (e) (hne : e ≠ d) : a.openSide P k (region P M o e) := by
    refine ⟨?_,(h e).1⟩
    by_contra he
    exact b.different hne _ _ (b.single (b.region_mem o e) hh he hs)
  refine ⟨o,d,hs,h₁,ho,?_⟩
  by_contra hm
  obtain ⟨i,hi,h₀⟩ := not_lost hm
  have e (l) : region P M (word M i) l = region P M o l :=
    same_bit (by rw [h₀];simp)
  have hv := b.forced (d:=d) hi (fun l hl => by rw [e];exact ho l hl)
  rw [e] at hv
  obtain ⟨X,hx,hX,hk,_⟩ := hv
  exact hs ⟨X,hx,hX,fun t => b.notP (t hk)⟩

end Outside

/-! ## Small traces cannot connect opposite points or long diagonals of a large side -/

open Axes
namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem far_large (h₀ : ∅ ∈ lost P M o) (d : Fin 4) :
    7 ≤ (region P M (anti o) d).card := by
  let H := region P M o d
  have hs : H ⊆ P := (c.region_row o d).sub.1
  have ht : insert ∅ (H.image (rel M o)) ⊆
      univ.filter (fun w : Word => d ∉ w) := by
    intro w hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hw with h|h
    · rw [h];simp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (outside_bit (hs hi)).mp hi
  have h := card_le_card ht
  have he : (∅:Word) ∉ H.image (rel M o) := fun hn =>
    (mem_sdiff.mp h₀).2 ((image_mono _ hs) hn)
  rw [card_insert_of_notMem he,card_image_of_injOn ((c.unique_rel o).mono hs),
    show ∀ d, (univ.filter fun w : Word => d ∉ w).card = 8 by decide] at h
  rw [c.opposite,card_sdiff_of_subset hs]
  change 7 ≤ P.card - H.card
  have := c.low
  omega

theorem together (hr : a.row P R) (ht : R.card ≤ 4) (hi : i ∈ R) (hj : j ∈ R) :
    ∃ d, (d ∈ rel M o i ↔ d ∈ rel M o j) := by
  obtain ⟨H,hh,hs⟩ := c.small_in hr ht
  obtain ⟨d,e⟩ := c.through_side hh (hs hi)
  have h := (in_region (hr.sub.1 hj)).mp (e ▸ hs hj : j ∈ region P M (word M i) d)
  exact ⟨d,by simp only [rel,mem_shift,h]⟩

theorem no_long (h₀ : ∅ ∈ lost P M o) (hr : a.row P R) (ht : R.card ≤ 4)
    (hi : i ∈ R) (hj : j ∈ R)
    (hi' : d ∈ rel M o i) (hj' : d ∈ rel M o j)
    (hd : ∀ e, (e ∈ rel M o i ↔ e ∈ rel M o j) → e = d) : False := by
  let H := region P M (anti o) d
  have hin (p) (hp : p ∈ R) (h : d ∈ rel M o p) : p ∈ H := by
    rw [show H = _ from c.opposite o d]
    exact mem_sdiff.mpr ⟨hr.sub.1 hp,fun t => (outside_bit (hr.sub.1 hp)).mp t h⟩
  have hsi := hin i hi hi'
  have hsj := hin j hj hj'
  obtain ⟨B,hb,hne,_,hs⟩ := c.extra_side (c.region_mem _ _) (c.far_large h₀ d) hr ht
    ⟨i,mem_inter.mpr ⟨hsi,hi⟩⟩
  obtain ⟨l,hl⟩ := c.through_side hb (hs (mem_inter.mpr ⟨hsi,hi⟩))
  have hv := hs (mem_inter.mpr ⟨hsj,hj⟩)
  rw [hl,in_region (hr.sub.1 hj)] at hv
  have e := hd l (by simp only [rel,mem_shift,hv])
  subst l
  exact hne (hl.trans (changed_bit hi'))

end Near

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
