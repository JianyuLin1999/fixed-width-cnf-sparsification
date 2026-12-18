import OverlapFibres

/-!
# Recovering an erased symbol costs at most one bit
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

theorem Tagged.narrow (ht : Tagged z G P) (hg : sol G ⊆ sol (blocks t b))
    (hb : width 2 G) (hu : u ∈ room z P) (hw : w u = none) :
    (options G w u).card ≤ 2 := by
  have h₁ : ((options G w u).erase (z u)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha d hd
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hd',hd⟩ := mem_erase.mp hd
    by_contra he
    obtain ⟨j,hj,hc⟩ := ht.2 _ (force_pair hg hb hw ha hd he)
    have h : j = pos u (z u) := hc.1 u ⟨a,d,he,Ne.symm ha',Ne.symm hd',rfl⟩
    exact room_iff.mp hu (h ▸ hj)
  by_cases h : z u ∈ options G w u
  · have := card_erase_add_one h
    omega
  rw [erase_eq_of_notMem h] at h₁
  exact h₁.trans (by decide)

structure Face (G : CNF (t*b)) (z : Word t b) (J : Finset (Fin t)) : Prop where
  valid : ∀ w, Shrinks z J w → read w ∈ sol G
  narrow : ∀ u ∈ J, ∀ w : Pattern t b, w u = none → (options G w u).card ≤ 2

theorem face (hz : read (filled z) ∈ sol G) (hg : sol G ⊆ sol (blocks t b))
    (hb : width 2 G) (hs : G.card+s ≤ t*b) :
    ∃ J : Finset (Fin t), J.card = s ∧ Face G z J := by
  obtain ⟨P,hp⟩ := marked hz
  obtain ⟨J,hj,he⟩ := exists_subset_card_eq (hp.many hg hs)
  exact ⟨J,he,fun _ hw => hp.valid hj hw,fun _ hu _ hw => hp.narrow hg hb (hj hu) hw⟩

theorem Shrinks.one (h : Shrinks z J w) (u : Fin t) :
    Shrinks z J (update w u (some (z u))) := by
  intro v
  by_cases he : v = u
  · subst v
    simp
  rw [update_of_ne he]
  exact h v

theorem Face.available (hf : Face G z J) (hw : Shrinks z J w) (u : Fin t) :
    z u ∈ options G w u := mem_filter.mpr ⟨mem_univ _,hf.valid _ (hw.one u)⟩

end
end Flagship.Binary.Multiplicity
