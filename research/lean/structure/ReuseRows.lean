import ReuseTrace
import TreeTransversals

/-!
# Replacing the ends of a pair by whole systems of rows
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

abbrev Site (R : Type*) (k m : ℕ) := (R × Fin k) × Fin m

def base (N : Graph R) (k : ℕ) : Graph (R × Fin k) := N.image (sheet k)

def family [Fintype R] (N : Graph R) (k m : ℕ) : Graph (Site R k m) :=
  blow (base N k) m

def onSite (X : Finset (Site R k m)) (u : R) :=
  sheet k {u} ⊆ downstairs X

variable [Fintype R] {X' : Finset (Site R k m)} {u' v' : R} {E' : Finset R}

omit [Fintype R] in
theorem one_on : onSite X' u' ↔ ∀ i, (u',i) ∈ downstairs X' := by
  simp [onSite,sheet,Finset.subset_iff]

omit [Fintype R] in
theorem every_on : sheet k E' ⊆ downstairs X' ↔ ∀ u ∈ E', onSite X' u := by
  simp [one_on,sheet,Finset.subset_iff]
  exact ⟨fun h a ha i => h a i ha,fun h a i ha => h a ha i⟩

theorem lit (hm : 0 < m) :
    ¬ Legal (family N k m) X' ↔ ∃ E ∈ N, ∀ u ∈ E, onSite X' u := by
  rw [family,blow_legal X' hm]
  constructor
  · intro hh
    unfold Legal at hh
    push Not at hh
    obtain ⟨F,hf,h⟩ := hh
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    exact ⟨E,he,every_on.mp h⟩
  rintro ⟨E,he,h⟩ h'
  exact h' _ (mem_image_of_mem (sheet k) he) (every_on.mpr h)

def selected (i : Fin k) (j : Fin m) (u : R) : Site R k m := ((u,i),j)

def ground (R : Type*) [Fintype R] [DecidableEq R] (i : Fin k) (j : Fin m) :=
  (univ : Finset R).image (selected i j)

def fixed (R : Type*) [Fintype R] (i : Fin k) (j : Fin m) :=
  (univ : Finset (Site R k m)).filter fun v => v.1.2 ≠ i ∧ v.2 = j

theorem number_free (i : Fin k) (j : Fin m) :
    (ground R i j).card = Fintype.card R := by
  have he : Injective (selected (R:=R) i j) := fun x y h =>
    congrArg (fun z => z.1.1) h
  rw [ground,card_image_of_injective _ he,card_univ]

theorem at_fixed (i : Fin k) (j : Fin m) (u : R) (l : Fin k) :
    (u,l) ∈ downstairs (fixed R i j) ↔ l ≠ i := by
  constructor
  · intro hh
    obtain ⟨x,hx,he⟩ := mem_image.mp hh
    have hl : x.1.2 = l := congrArg (@Prod.snd R (Fin k)) he
    exact fun hi => (mem_filter.mp hx).2.1 (hl.trans hi)
  exact fun h => mem_image.mpr ⟨((u,l),j),mem_filter.mpr ⟨mem_univ _,h,rfl⟩,rfl⟩

theorem at_pair (i : Fin k) (j : Fin m) (x y z : R) :
    onSite (insert (selected i j x) (insert (selected i j y) (fixed R i j))) z ↔
    z ∈ ({x,y} : Finset R) := by
  rw [one_on]
  have he : ∀ l, (z,l) ∈ downstairs
      (insert (selected i j x) (insert (selected i j y) (fixed R i j))) ↔
      ((z,l) = (x,i) ∨ (z,l) = (y,i) ∨ l ≠ i) := by
    intro l
    simp only [downstairs,image_insert,selected,mem_insert]
    rw [←downstairs,at_fixed]
  constructor
  · intro hh
    simpa using (he i).mp (hh i)
  · intro hh l
    apply (he l).mpr
    by_cases hil : l = i
    · simpa [hil] using hh
    exact .inr (.inr hil)

theorem based (N : Graph R) (hk : 0 < k) (m : ℕ)
    (hn : ∀ E ∈ N, E.card = 2) :
    Based (family N k m) univ ∧ ∀ E ∈ family N k m, E.card = 2*k := by
  have h₁ : ∀ E ∈ family N k m, E.card = 2*k := by
    intro E he
    obtain ⟨F,hF,h⟩ := mem_biUnion.mp he
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hF
    rw [count_copy,sheet,card_product,hn D hD,card_univ,Fintype.card_fin]
  exact ⟨fun E he => ⟨card_pos.mp (by rw [h₁ E he]; omega),subset_univ _⟩,h₁⟩

end
end Flagship.Containers.Routing.Reused.Hierarchy
