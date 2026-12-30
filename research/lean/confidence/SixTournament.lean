import SixWords

/-!
# Integral assignments for four coordinates with three missing words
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

namespace Schedule

/-- Binary index of the representative of an antipodal pair omitting coordinate 3. -/
def tag (w : Word) : Fin 8 :=
  let x := if 3 ∈ w then univ \ w else w
  ⟨(if 0 ∈ x then 1 else 0) + (if 1 ∈ x then 2 else 0) + (if 2 ∈ x then 4 else 0),by
    split_ifs <;> omega⟩

theorem tag_opp : ∀ w : Word, tag (univ \ w) = tag w := by decide

/-- Row d contains d. Each distinct pair of directions is oriented once. -/
def targets : Fin 14 → Fin 4 → Word :=
  ![
    ![{0,1,2,3},{1},{1,2,3},{1,3}],
    ![{0,1,2,3},{1,2,3},{2,3},{3}],
    ![{0},{0,1,3},{0,1,2,3},{0,3}],
    ![{0,1},{1},{0,1,2,3},{0,1,3}],
    ![{0,3},{0,1,2,3},{0,2,3},{3}],
    ![{0,2},{0,1,2,3},{2,3},{0,3}],
    ![{0,1,3},{1,3},{0,1,2,3},{3}],
    ![{0,1},{1,2,3},{0,2,3},{0,3}],
    ![{0,1,3},{1,2,3},{0,2,3},{3}],
    ![{0,2},{0,1},{1,2,3},{0,1,3}],
    ![{0,1,2},{1,3},{1,2,3},{0,3}],
    ![{0,2,3},{0,1,2},{2,3},{1,3}],
    ![{0,1,3},{1,2},{0,2,3},{1,3}],
    ![{0,1,2},{1,2},{2,3},{0,1,3}]]

def mask : Fin 14 → ℕ := ![39,139,83,29,197,105,177,78,150,58,226,172,116,216]

set_option maxHeartbeats 3000000 in
theorem valid : ∀ r d, d ∈ targets r d ∧
    (mask r).testBit (tag (targets r d)).val = true ∧
    ∀ e, d ≠ e → (d ∈ targets r e ↔ e ∉ targets r d) := by decide

set_option maxHeartbeats 10000000 in
theorem avoid : ∀ i j k : Fin 8, ∃ r,
    (mask r).testBit i.val = false ∧ (mask r).testBit j.val = false ∧
    (mask r).testBit k.val = false := by decide +kernel

theorem plan (B : Finset Word) (he : B.card = 3) :
    ∃ t : Fin 4 → Word, (∀ d, d ∈ t d ∧ t d ∉ B ∧ (univ \ t d) ∉ B) ∧
      ∀ d e, d ≠ e → (d ∈ t e ↔ e ∉ t d) := by
  obtain ⟨x,y,z,_,_,_,e⟩ := card_eq_three.mp he
  obtain ⟨r,hx,hy,hz⟩ := avoid (tag x) (tag y) (tag z)
  have hv (w) (h : w ∈ B) : (mask r).testBit (tag w).val = false := by
    rw [e,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  refine ⟨targets r,fun d => ⟨(valid r d).1,?_,?_⟩,fun d => (valid r d).2.2⟩
  · intro h
    have := hv _ h
    rw [(valid r d).2.1] at this
    contradiction
  intro h
  have := hv _ h
  rw [tag_opp,(valid r d).2.1] at this
  contradiction

end Schedule

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
