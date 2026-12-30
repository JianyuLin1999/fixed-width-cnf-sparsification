import SixTargets

/-!
# Six present sites for the last four tests
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

structure Sites (B : Finset Word) (d e f g : Fin 4) : Prop where
  de : d ≠ e
  df : d ≠ f
  dg : d ≠ g
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  all : ∀ l, l = d ∨ l = e ∨ l = f ∨ l = g
  first : ({e} : Word) ∉ B
  base : ({f} : Word) ∉ B
  joint : ({e,f} : Word) ∉ B
  across : ({d,f} : Word) ∉ B
  last : ({f,g} : Word) ∉ B
  far : (anti {f}) ∉ B
  alt : ({e,g} : Word) ∉ B ∨ ({e,f,g} : Word) ∉ B

/- With the origin absent, at most one further word must be avoided. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem choose_sites (B : Finset Word) (d : Fin 4) (hb : B.card ≤ 2) (h₀ : ∅ ∈ B) :
    ∃ e f g, Sites B d e f g := by
  have tab : ∀ d : Fin 4, ∀ w ∈ (univ : Finset Word), ∃ e f g : Fin 4,
      ((d ≠ e ∧ d ≠ f ∧ d ≠ g) ∧ (e ≠ f ∧ e ≠ g ∧ f ≠ g)) ∧
      (∀ l : Fin 4, l = d ∨ l = e ∨ l = f ∨ l = g) ∧
      (({e}:Word) ≠ w ∧ ({f}:Word) ≠ w ∧ ({e,f}:Word) ≠ w) ∧
      ({d,f}:Word) ≠ w ∧ ({f,g}:Word) ≠ w ∧ anti {f} ≠ w := by decide
  obtain ⟨w,hw⟩ : ∃ w : Word, ∀ y ∈ B, y ≠ ∅ → y = w := by
    by_cases h : ∃ w ∈ B, w ≠ ∅
    · obtain ⟨w,h,h'⟩ := h
      exact ⟨w,fun y hy hn => two_holes hb h₀ hy h hn h'⟩
    exact ⟨∅,fun y hy hn => (h ⟨y,hy,hn⟩).elim⟩
  obtain ⟨e,f,g,⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩,h₇,⟨ha,hb',hc⟩,hd,he,hf⟩ := tab d w (mem_univ w)
  have good (y : Word) (h : y ≠ w) (hs : y ≠ ∅) : y ∉ B := fun ht => h (hw y ht hs)
  refine ⟨e,f,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,good _ ha (by simp),good _ hb' (by simp),
    good _ hc (by simp),good _ hd (by simp),good _ he (by simp),good _ hf ?_,?_⟩
  · exact nonempty_iff_ne_empty.mp ⟨d,by simp [h₂]⟩
  by_cases ht : ({e,g}:Word) ∈ B
  · right;intro ht'
    have e' := two_holes hb h₀ ht ht' (by simp) (by simp)
    have h : f ∈ ({e,g}:Word) := by rw [e'];simp
    simp [h₄.symm,h₆] at h
  exact Or.inl ht

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
