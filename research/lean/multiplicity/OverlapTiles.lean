import OverlapRead

/-!
# A piece on a block either names one leaf or keeps a pair and the centre
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def fixed (u : Fin t) (a : Fin b) : CNF (t*b) :=
  univ.image fun d : Fin b => {(pos u d,decide (a ≠ d))}

def free (u : Fin t) (a d : Fin b) : CNF (t*b) :=
  insert (edge u a d) ((univ \ {a,d}).image fun e : Fin b => {(pos u e,true)})

def tile (u : Fin t) (a d : Fin b) (o : Option (Fin b)) : CNF (t*b) :=
  o.elim (free u a d) (fixed u)

theorem tile_width (u : Fin t) (a d : Fin b) (o : Option (Fin b)) :
    width 2 (tile u a d o) := by
  intro c hc
  cases o with
  | none =>
    rcases mem_insert.mp (show c ∈ free u a d from hc) with rfl|hc
    · exact (card_insert_le _ _).trans (by simp)
    obtain ⟨e,_,rfl⟩ := mem_image.mp hc
    simp
  | some y =>
    obtain ⟨e,_,rfl⟩ := mem_image.mp (show c ∈ fixed u y from hc)
    simp

theorem tile_size (u : Fin t) (had : a ≠ d) (o : Option (Fin b)) :
    (tile u a d o).card + (if o = none then 1 else 0) ≤ b := by
  cases o with
  | none =>
    have h₀ : ({a,d} : Finset (Fin b)).card ≤ b := by
      simpa using card_le_card (subset_univ ({a,d} : Finset (Fin b)))
    have h₁ : (free u a d).card ≤ (univ \ {a,d} : Finset (Fin b)).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair had] at h₁
    rw [card_pair had] at h₀
    change (free u a d).card + 1 ≤ b
    omega
  | some y =>
    simp only [tile,Option.elim_some,reduceCtorEq,if_false,add_zero,fixed]
    exact card_image_le.trans (by simp)

theorem fixed_iff : A ∈ sol (fixed u a) ↔ ∀ j, A (pos u j) = decide (a ≠ j) := by
  simp [sol,fixed]

theorem free_iff :
    A ∈ sol (free u a d) ↔
     (A (pos u a) = true ∨ A (pos u d) = true) ∧
       ∀ j, j ≠ a → j ≠ d → A (pos u j) = true := by
  constructor
  · intro h
    refine ⟨edge_ok.mp (h _ (mem_insert_self _ _)),fun j ha hd => ?_⟩
    obtain ⟨l,hl,he⟩ := h {(pos u j,true)} (by
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨j,by simp [ha,hd],rfl⟩)
    rw [mem_singleton] at hl
    subst l
    exact he
  rintro ⟨h₁,h₂⟩ c hc
  rcases mem_insert.mp hc with rfl|h
  · exact edge_ok.mpr h₁
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  simp at hj
  exact ⟨_,mem_singleton_self _,h₂ j hj.1 hj.2⟩

end
end Flagship.Binary.Multiplicity
