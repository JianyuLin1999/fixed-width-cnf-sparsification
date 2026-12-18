import PrintedModel

/-!
# A minimal set with fewer incident clauses than variables
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

def uses (i : Fin n) (c : Clause n) := ∃ a, (i,a) ∈ c

def incident (G : CNF n) (X : Finset (Fin n)) :=
  G.filter fun c => ∃ i ∈ X, uses i c

@[simp] theorem incident_mem : c ∈ incident G X ↔ c ∈ G ∧ ∃ i ∈ X, uses i c :=
  mem_filter

structure Minimal (G : CNF n) (X : Finset (Fin n)) : Prop where
  few : (incident G X).card < X.card
  least : ∀ U ⊆ X, U.card < X.card → U.card ≤ (incident G U).card

theorem minimal (h : G.card < W.card) : ∃ X ⊆ W, Minimal G X := by
  let z := W.powerset.filter fun X => (incident G X).card < X.card
  have hw : W ∈ z := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),
    (card_filter_le _ _).trans_lt h⟩
  obtain ⟨X,hx,hmin⟩ := exists_min_image z card ⟨_,hw⟩
  obtain ⟨hw',h₁⟩ := mem_filter.mp hx
  have h' := mem_powerset.mp hw'
  refine ⟨X,h',h₁,fun U hu hlt => ?_⟩
  by_contra! hf
  exact (not_le.mpr hlt) (hmin U (mem_filter.mpr
    ⟨mem_powerset.mpr (hu.trans h'),hf⟩))

theorem Minimal.element (h : Minimal G X) : X.Nonempty :=
  card_pos.mp (Nat.zero_le _ |>.trans_lt h.few)

theorem Minimal.fixed (h : Minimal G X) (hi : i ∈ X) :
    incident G (X.erase i) = incident G X := by
  have h' := h.few
  have hl := h.least _ (erase_subset _ _) (card_erase_lt_of_mem hi)
  have he := card_erase_add_one hi
  apply eq_of_subset_of_card_le _ (by omega)
  intro c hc
  obtain ⟨hc,j,hj,hj'⟩ := incident_mem.mp hc
  exact incident_mem.mpr ⟨hc,j,mem_of_mem_erase hj,hj'⟩

theorem Minimal.size (h : Minimal G X) : (incident G X).card + 1 = X.card := by
  obtain ⟨i,hi⟩ := h.element
  have hf := h.few
  have hl := h.least _ (erase_subset _ _) (card_erase_lt_of_mem hi)
  rw [h.fixed hi] at hl
  have he := card_erase_add_one hi
  omega

theorem Minimal.double (h : Minimal G X) (hc : c ∈ incident G X) (hw : width 2 G) :
    ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧ ∃ a d, c = {(i,a),(j,d)} := by
  obtain ⟨hg,i,hi,a,ha⟩ := incident_mem.mp hc
  rw [← h.fixed hi] at hc
  obtain ⟨_,j,hj,d,hd⟩ := incident_mem.mp hc
  obtain ⟨he,hj⟩ := mem_erase.mp hj
  refine ⟨i,hi,j,hj,Ne.symm he,a,d,Eq.symm ?_⟩
  have h₂ : ({(i,a),(j,d)} : Clause n).card = 2 := card_pair (by simp [Ne.symm he])
  exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hd⟩) ((hw c hg).trans_eq h₂.symm)

end
end Flagship.Binary.Parity
