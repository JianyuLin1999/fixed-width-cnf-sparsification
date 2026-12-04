import MainBound

/-! A word of zero sets represents a unique Boolean assignment on exactly the
original product coordinates. Counting words incurs no multiplicity. -/
namespace ExactWidth.Prefix
open Finset Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

noncomputable def assignmentEquiv (t : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    W t V ≃ ((Fin t × V) → Bool) where
  toFun := eval
  invFun z i := univ.filter fun v => z (i,v) = false
  left_inv w := by
    funext i
    ext v
    simp [eval]
  right_inv z := by
    funext iv
    obtain ⟨i,v⟩ := iv
    cases hz : z (i,v) <;> simp [eval,hz]

noncomputable def assignments (t : ℕ) (R : Finset (Finset V)) :
    Finset ((Fin t × V) → Bool) :=
  (Fintype.piFinset (fun _ : Fin t => R)).map (assignmentEquiv t V).toEmbedding

theorem assignments_card (t : ℕ) (R : Finset (Finset V)) :
    (assignments t R).card=R.card^t := by simp [assignments]

theorem models_card (G : Formula (Fin t × V)) (R : Finset (Finset V)) :
    ((assignments t R).filter (models G)).card=(accepted G R).card := by
  classical
  rw [assignments,Finset.filter_map,Finset.card_map]
  rfl

theorem assignments_sound (H R : Finset (Finset V))
    (safe : ∀ Z∈R,∀ e∈H,¬e⊆Z) :
    ∀ z∈assignments t R,models (input t H) z := by
  classical
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  exact (input_spec H w).2 (fun i => safe (w i) ((Fintype.mem_piFinset.mp hw) i))

end ExactWidth.Prefix
