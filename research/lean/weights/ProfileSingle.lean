import ProfileEstimate

/-!
# Testing one block through all subfamilies of its labels
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}

def Once (H : Graph V) (D : Finset V) : Prop :=
  ∀ E ∈ H, ∀ v ∈ E, v ∈ D → ∀ u ∈ E, u ∈ D → u = v

def kill (H : Graph V) (D Y : Finset V) :=
  D.filter fun v => ¬ Legal H (insert v Y)

theorem check_single (h : Once H D) (hy : Legal H Y) (hx : X ⊆ D) :
    Legal H (X ∪ Y) ↔ Disjoint (kill H D Y) X := by
  constructor
  · intro hl
    apply disjoint_left.mpr
    intro v hv he
    exact (mem_filter.mp hv).2 (hl.mono (insert_subset (mem_union_left _ he) subset_union_right))
  intro ha E he hs
  obtain ⟨v,hv,hh⟩ := not_subset.mp (hy E he)
  have ht := (mem_union.mp (hs hv)).resolve_right hh
  refine disjoint_left.mp ha (mem_filter.mpr ⟨hx ht,?_⟩) ht
  intro hl
  apply hl E he
  intro u hu
  rcases mem_union.mp (hs hu) with h₁|h₁
  · rw [h E he v hv (hx ht) u hu (hx h₁)];exact mem_insert_self _ _
  · exact mem_insert_of_mem h₁

def Coupled (W : Finset V) (source : Finset V → Finset J)
    (labels : Finset J) (cost : J → ℝ) (p T : ℝ) : Prop :=
  (∀ X ⊆ W, source X ⊆ labels) ∧
  ∀ P ⊆ labels, law W p (fun X => if Disjoint P (source X) then 1 else 0) ≤
    Real.exp (-(T * ∑ l ∈ P, cost l))

omit [DecidableEq V] in
theorem local_compare (h : Once Outer labels) (g : Coupled W source labels cost p T)
    (Y : Finset J) :
    law W p (fun X => okay Outer (source X ∪ Y)) ≤
    mean labels cost T (fun Z => okay Outer (Z ∪ Y)) := by
  by_cases hy : Legal Outer Y
  · have hh := g.2 (kill Outer labels Y) (filter_subset _ _)
    rw [←missing (show kill Outer labels Y ⊆ labels from filter_subset _ _) cost T] at hh
    apply le_trans _ (hh.trans _)
    · exact (law_congr (fun X hx => by simp only [okay,check_single h hy (g.1 X hx)]) p).le
    · exact (same (fun Z hz => by simp only [okay,check_single h hy hz]) cost T).le
  have hf (Z : Finset J) : okay Outer (Z ∪ Y) = 0 :=
    if_neg fun he => hy (he.mono subset_union_right)
  simp only [hf,law_const,fixed,le_refl]

end
end Flagship.Containers.Routing.Profile
