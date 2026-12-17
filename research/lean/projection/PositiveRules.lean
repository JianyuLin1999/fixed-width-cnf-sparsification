import PartialShatter

/-!
# A semantic form of a bound on distinct positive supports
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Flagship.Projected

def Controlled (S W : Finset (Finset V)) :=
  ∀ Z, (∀ U ∈ S, U ⊆ Z → ∃ Y ∈ W, U ⊆ Y ∧ Y ⊆ Z) → Z ∈ W

def support (C : Clause V) : Finset V :=
  (C.filter fun l => l.2 = true).image Prod.fst

def supports (F : CNF V) := F.image support

def footprint (R : Finset V) (S : Finset (Finset V)) := S.image (fun U => U ∩ R)

def bits (Z : Finset V) : Assignment V := fun v => decide (v ∉ Z)

def models [Fintype V] (F : CNF V) := univ.filter fun Z : Finset V => Sat F (bits Z)

@[simp] theorem mem_models [Fintype V] {F : CNF V} {Z : Finset V} :
    Z ∈ models F ↔ Sat F (bits Z) := by simp [models]

@[simp] theorem in_support {v : V} {C : Clause V} :
    v ∈ support C ↔ (v,true) ∈ C := by
  rw [support,mem_image]
  constructor
  · rintro ⟨⟨v,b⟩,h,rfl⟩
    obtain ⟨h,hb⟩ := mem_filter.mp h
    change b = true at hb
    subst b
    exact h
  exact fun h => ⟨(v,true),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem controlled [Fintype V] (F : CNF V) : Controlled (supports F) (models F) := by
  intro Z hz
  rw [mem_models]
  intro C hc
  by_cases h : support C ⊆ Z
  · obtain ⟨Y,hy,hu,hv⟩ := hz _ (mem_image_of_mem _ hc) h
    obtain ⟨⟨v,b⟩,hl,he⟩ := mem_models.mp hy C hc
    cases b
    · exact ⟨(v,false),hl,by simpa [bits] using hv (by simpa [bits] using he : v ∈ Y)⟩
    have hn : v ∉ Y := by simpa [bits] using he
    exact (hn (hu (in_support.mpr hl))).elim
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  exact ⟨(v,true),in_support.mp hv,by simp [bits,hv']⟩

theorem footprint_small (R : Finset V) (S : Finset (Finset V)) :
    (footprint R S).card ≤ S.card := card_image_le

variable {K : Type} [Fintype K] [DecidableEq K]

structure Display (R T : Finset V) (A : Finset I) (f : I → Finset V)
    (F : (I → Finset K) → Finset V) : Prop where
  on_points : ∀ w, F w ∩ R ⊆ T
  marked : ∀ i ∈ A, f i ⊆ R
  letters : ∀ i ∈ A, ∃ v : K → V, univ.image v = f i ∧ ∀ w a, v a ∈ F w ↔ a ∈ w i
  changes : ∀ w w' v, v ∈ F w → v ∉ F w' → ∃ i ∈ A, v ∈ f i ∧ w i ≠ w' i

end
end Robust.Explicit
