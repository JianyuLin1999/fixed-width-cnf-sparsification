import SixTargets
import SixVisible

/-!
# Propagation from a point to a neighbor in an open direction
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

theorem propagate (hi : i ∈ P) (hj : j ∈ P) (hx : a.row a.J X)
    (hi' : i ∈ X) (hk : k ∈ X) (ht : word M j = turn (word M i) e)
    (ho : a.openSide P k (region P M (word M i) e)) : j ∈ X := by
  by_contra h
  have he : turn (word M i) e ∉ holes P M :=
    fun hn => (mem_sdiff.mp hn).2 (mem_image.mpr ⟨j,hj,ht⟩)
  have hn (l) (hl : l ∈ P) (h' : word M l = turn (word M i) e) : l ∉ X := by
    rw [b.unique hl hj (h'.trans ht.symm)]
    exact h
  choose t h₀ h₁ h₂ h₃ h₄ using b.target hi he
  choose Y hr h₅ h₆ h₇ h₈ using fun d =>
    b.one_test hi (h₀ d) hx hi' hk he hn (h₁ d) (h₂ d) (h₃ d)
  refine b.reserve hi ho (Axes.locate hi _) Y t hr
    (fun d => ⟨h₀ d,h₅ d,h₆ d,h₇ d⟩) ?_
  intro R hR d f hd hf
  by_contra ne
  have s (l m) (hl : pays (Y l) (t l) R) (hm : pays (Y m) (t m) R) (h : l ≠ m) :
      turn (word M i) l ∉ holes P M := fun hn =>
    disjoint_left.mp hl.1 (h₈ l hn (h₄ m l h.symm hn)) hm.2
  have hiR := disjoint_left.mp hd.1 (h₆ d)
  have h₉ := mem_inter.mpr ⟨h₀ d,hd.2⟩
  have ht' := a.trace hR b.wide.ground ⟨t d,h₉⟩ (fun h => hiR (h hi))
  exact hiR (mem_inter.mp (b.between hi (h₀ d) (h₀ f)
    (h₂ d (s d f hd hf ne)) (h₂ f (s f d hf hd (Ne.symm ne))) ne
    ht' h₉ (mem_inter.mpr ⟨h₀ f,hf.2⟩))).2

end Outside

/-! ## Words relative to a specified origin -/

def shift (o w : Word) : Word := univ.filter (fun d => ¬(d ∈ w ↔ d ∈ o))

def rel (M : Fin 4 → Finset I) (o : Word) (i : I) : Word := shift o (word M i)

def lost (P : Finset I) (M : Fin 4 → Finset I) (o : Word) :=
  univ \ P.image (rel M o)

section
variable {M : Fin 4 → Finset I} {d e : Fin 4} {x y w o : Word}

@[simp] theorem mem_shift : d ∈ shift o w ↔ ¬(d ∈ w ↔ d ∈ o) := by simp [shift]

theorem shift_shift (o w : Word) : shift o (shift o w) = w := by
  ext; simp only [mem_shift];tauto

theorem shift_one (o w : Word) (d : Fin 4) : shift o (turn w d) = turn (shift o w) d := by
  ext e
  by_cases h : e = d
  · subst e; simp only [mem_shift,turn_here];tauto
  rw [turn_there h,mem_shift,mem_shift,turn_there h]

theorem outside_bit (hi : i ∈ P) :
    i ∈ region P M o d ↔ d ∉ rel M o i := by
  rw [Axes.in_region hi,rel,mem_shift,not_not]

theorem same_bit (h : d ∉ rel M o i) : region P M (word M i) d = region P M o d :=
  region_eq (not_not.mp (mem_shift.not.mp h))

theorem changed_bit (h : d ∈ rel M o i) :
    region P M (word M i) d = region P M (anti o) d := by
  have ht := mem_shift.mp h
  apply region_eq
  rw [anti_mem]
  tauto

theorem adjacent (h : rel M o j = turn (rel M o i) d) : word M j = turn (word M i) d := by
  unfold rel at h
  rw [← shift_one] at h
  exact (Function.LeftInverse.injective (f:=shift o) (g:=shift o) (shift_shift o)) h

theorem not_lost (h : w ∉ lost P M o) : ∃ i ∈ P, rel M o i = w := by
  have ht : w ∈ P.image (rel M o) := by
    by_contra h'
    exact h (mem_sdiff.mpr ⟨mem_univ _,h'⟩)
  exact mem_image.mp ht

end

namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e : Fin 4} {x y w o : Word}
include c

theorem unique_rel (o : Word) : Set.InjOn (rel M o) (P : Set I) :=
  fun _ hi _ hj h => c.unique hi hj (Function.LeftInverse.injective
    (f:=shift o) (g:=shift o) (shift_shift o) h)

theorem gap (o : Word) : (lost P M o).card ≤ 2 := by
  rw [lost,card_sdiff_of_subset (subset_univ _),all_words,card_image_of_injOn (c.unique_rel o)]
  have := c.low
  omega

end Near

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
