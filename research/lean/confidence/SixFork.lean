import SixChoiceSites
import SixBlocked

/-!
# A small trace spanning two directions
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

structure Fork (P : Finset I) (M : Fin 4 → Finset I) (k : I) (o : Word)
    (e f g : Fin 4) (X : Finset I) : Prop where
  host : a.row a.J X
  exterior : k ∈ X
  trace : a.row P (P ∩ X)
  small : (P ∩ X).card ≤ 4
  first : ∃ i ∈ P ∩ X, rel M o i = {e}
  joint : ∃ j ∈ P ∩ X, rel M o j = {e,f}
  last : ∃ p ∈ P ∩ X, e ∈ rel M o p ∧ g ∈ rel M o p

section
variable {M : Fin 4 → Finset I} {d : Fin 4} {o : Word}

theorem inside_bit (hi : i ∈ P) :
    i ∈ region P M (anti o) d ↔ d ∈ rel M o i := by
  rw [Axes.in_region hi,anti_mem,rel,mem_shift]
  tauto

theorem match_bit (hi : i ∈ P) (o : Word) :
    i ∈ region P M (word M j) d ↔ (d ∈ rel M o i ↔ d ∈ rel M o j) := by
  rw [Axes.in_region hi,rel,rel,mem_shift,mem_shift]
  tauto

end

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem make_fork (s : Sites (lost P M o) d e f g)
    (hn : ¬a.extendsSide P (region P M o d))
    (ho : ∀ l, l ≠ d → a.openSide P k (region P M o l)) :
    ∃ X, a.Fork P M k o e f g X := by
  obtain ⟨i,hi,he⟩ := not_lost s.first
  obtain ⟨j,hj,hf⟩ := not_lost s.joint
  obtain ⟨X,hx,hd,hk,hix,hr⟩ := b.witness hi
  have his : i ∈ region P M o d := (outside_bit hi).mpr (by simp [he,s.de])
  have hi' := mem_inter.mpr ⟨hi,hix⟩
  have hs : (P ∩ X).card ≤ 4 := by
    by_contra! h
    have hh : P ∩ X ∈ a.sides P := a.mem_sides.mpr ⟨hr,h⟩
    exact b.none_here (b.region_mem _ _) hn his hh ⟨X,hx,rfl,hk,hd⟩ hi'
  have hj' := b.grow hx hk hi' he (ho f s.df.symm) (by simp [s.ef.symm]) hj
    (hf.trans (pair_comm e f))
  refine ⟨X,hx,hk,hr,hs,⟨i,hi',he⟩,⟨j,hj',hf⟩,?_⟩
  rcases s.alt with h|h
  · obtain ⟨p,hp,hw⟩ := not_lost h
    have hp' := b.grow hx hk hi' he (ho g s.dg.symm) (by simp [s.eg.symm]) hp
      (hw.trans (pair_comm e g))
    exact ⟨p,hp',by simp [hw]⟩
  obtain ⟨p,hp,hw⟩ := not_lost h
  have hp' := b.grow hx hk hj' hf (ho g s.dg.symm) (by simp [s.eg.symm,s.fg.symm]) hp
    (hw.trans (by ext; simp;tauto))
  exact ⟨p,hp',by simp [hw]⟩

end Outside

/-! ## The last point and the only large trace that can pay for it -/

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem last_out (s : Sites (lost P M o) d e f g) (h₀ : ∅ ∈ lost P M o)
    (v : a.Fork P M k o e f g X) (hq : q ∈ P) (hu : rel M o q = anti {f}) : q ∉ X := by
  intro ht
  let H := region P M (anti o) e
  obtain ⟨i,hi,hw⟩ := v.first
  obtain ⟨j,hj,hz⟩ := v.joint
  have hi' : i ∈ H := (inside_bit (mem_inter.mp hi).1).mpr (by simp [hw])
  have hj' : j ∈ H := (inside_bit (mem_inter.mp hj).1).mpr (by simp [hz])
  have hq' : q ∈ H := (inside_bit hq).mpr (by simp [hu,s.ef])
  obtain ⟨B,hb,hne,_,hs⟩ := b.extra_side (b.region_mem _ _) (b.far_large h₀ e)
    v.trace v.small ⟨i,mem_inter.mpr ⟨hi',hi⟩⟩
  obtain ⟨l,hl⟩ := b.through_side hb (hs (mem_inter.mpr ⟨hi',hi⟩))
  have hh := hs (mem_inter.mpr ⟨hq',mem_inter.mpr ⟨hq,ht⟩⟩)
  rw [hl,match_bit hq o,hu,hw] at hh
  rcases s.all l with rfl|rfl|rfl|rfl
  · simp [s.df,s.de] at hh
  · exact hne (hl.trans (changed_bit (by simp [hw])))
  · have h := hs (mem_inter.mpr ⟨hj',hj⟩)
    rw [hl,match_bit (mem_inter.mp hj).1 o,hz,hw] at h
    simp [s.ef.symm] at h
  · simp [s.fg.symm,s.eg.symm] at hh

theorem large_bill (s : Sites (lost P M o) d e f g)
    (v : a.Fork P M k o e f g X) (hu : rel M o q = anti {f})
    (hh : H ∈ a.sides P) (hq : q ∈ H) (hd : Disjoint X H) :
    H = P \ region P M o d := by
  obtain ⟨l,hl⟩ := b.through_side hh hq
  have h (p) (hp : p ∈ P ∩ X) : ¬(l ∈ rel M o p ↔ l ∈ anti {f}) := by
    intro hm
    have hp' := (match_bit (j:=q) (d:=l) (mem_inter.mp hp).1 o).mpr (by rw [hu];exact hm)
    exact disjoint_left.mp hd (mem_inter.mp hp).2 (hl.symm ▸ hp')
  obtain ⟨i,hi,hw⟩ := v.first
  obtain ⟨p,hp,_,hg⟩ := v.last
  rcases s.all l with rfl|rfl|rfl|rfl
  · exact hl.trans ((changed_bit (by simp [hu,s.df])).trans (b.opposite o _))
  · exact (h i hi (by simp [hw,s.ef])).elim
  · exact (h i hi (by simp [hw,s.ef.symm])).elim
  · exact (h p hp (by simp [hg,s.fg.symm])).elim

end Outside

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
