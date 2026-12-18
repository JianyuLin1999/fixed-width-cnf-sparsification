import OverlapPins

/-!
# A linear clause saving gives many simultaneous independent erasures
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

theorem Tagged.forced (ht : Tagged z G P) (hg : sol G ⊆ sol (blocks t b))
    (hn : pos u a ∉ P) : z u = a := by
  by_contra ha
  let A := update (read (filled z)) (pos u a) false
  have hk : A ∈ sol G := by
    refine ht.keep (fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hn) _ _) ?_
    intro v e d hed he hd
    by_cases h : pos v e = pos u a
    · right
      have h₁ : pos v d ≠ pos u a := by rw [← h]; simp [Ne.symm hed]
      exact (update_of_ne h₁ _ _).trans (pos_pair hd)
    exact Or.inl ((update_of_ne h _ _).trans (pos_pair he))
  have h₁ : A (pos u (z u)) = false := by simp [A,ha]
  exact ha (at_most.mp (hg hk) _ _ _ h₁ (by simp [A]))

def room (z : Word t b) (P : Finset (Fin (t*b))) : Finset (Fin t) :=
  univ.filter fun u => pos u (z u) ∉ P

@[simp] theorem room_iff : u ∈ room z P ↔ pos u (z u) ∉ P := by simp [room]

theorem Tagged.many (ht : Tagged z G P) (hg : sol G ⊆ sol (blocks t b))
    (hs : G.card+s ≤ t*b) : s ≤ (room z P).card := by
  let T := (univ : Finset (Fin (t*b))) \ P
  have he : T ⊆ (room z P).image (fun u => pos u (z u)) := by
    intro j hj
    obtain ⟨u,a,rfl⟩ := positions j
    have hn := (mem_sdiff.mp hj).2
    have ha := ht.forced hg hn
    exact mem_image.mpr ⟨u,room_iff.mpr (ha ▸ hn),by rw [ha]⟩
  have hu : T.card + P.card = t*b := by
    rw [show T = _ from rfl, card_sdiff_add_card_eq_card (subset_univ P), card_univ,Fintype.card_fin]
  have hp := ht.1
  have hc := (card_le_card he).trans card_image_le
  omega

def Shrinks (z : Word t b) (J : Finset (Fin t)) (w : Pattern t b) :=
  ∀ u, w u = some (z u) ∨ (u ∈ J ∧ w u = none)

theorem Tagged.valid (ht : Tagged z G P) (hj : J ⊆ room z P)
    (hw : Shrinks z J w) : read w ∈ sol G := by
  refine ht.keep ?_ ?_
  · intro j hj'
    obtain ⟨u,a,rfl⟩ := positions j
    rcases hw u with h|h
    · simp only [read,pos,Equiv.symm_apply_apply,h,filled]
    have ha : z u ≠ a := fun e => room_iff.mp (hj h.1) (e ▸ hj')
    exact (show read w (pos u a) = true by simp [h.2]).trans (pos_pair ha).symm
  intro u a d _ ha _
  left
  rcases hw u with h|h
  · simp [h,ha]
  simp [h.2]

end
end Flagship.Binary.Multiplicity
