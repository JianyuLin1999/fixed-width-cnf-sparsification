import PointAlert

/-!
# Transferring a safe certificate between two samples
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def Among (A : Graph V) (L : Finset V → Finset V → Prop)
    (u : Finset V × Finset V) : Set (Finset V) :=
  {E | E ∈ A ∧ E ⊆ u.1 ∪ u.2 ∧ L E (u.1 ∪ E)}

def Down (L : Finset V → Finset V → Prop) : Prop :=
  ∀ E, ∀ {X Y}, X ⊆ Y → L E Y → L E X

omit [DecidableEq V] in
theorem order_wf : WellFounded (WellOrderingRel (α := Finset V)) := IsWellFounded.wf

def take (A : Graph V) (L : Finset V → Finset V → Prop)
    (u : Finset V × Finset V) :=
  if h : (Among A L u).Nonempty then order_wf.min _ h else ∅

theorem take_mem (h : (Among A L u).Nonempty) : take A L u ∈ Among A L u := by
  rw [take, dif_pos h]
  exact order_wf.min_mem _ h

theorem take_same (h : (Among A L u).Nonempty) (hz : take A L u ∈ Among A L z)
    (hs : Among A L z ⊆ Among A L u) :
    take A L z = take A L u := by
  have hn : (Among A L z).Nonempty := ⟨_,hz⟩
  apply Std.Trichotomous.trichotomous (r := WellOrderingRel)
  · rw [show take A L u = order_wf.min _ h from dif_pos h]
    exact order_wf.not_lt_min _ (hs (take_mem hn))
  · rw [show take A L z = order_wf.min _ hn from dif_pos hn]
    exact order_wf.not_lt_min _ hz

def mark (A : Graph V) (L : Finset V → Finset V → Prop)
    (u : Finset V × Finset V) := take A L u \ u.1

def pass (A : Graph V) (L : Finset V → Finset V → Prop)
    (u : Finset V × Finset V) :=
  (u.1 ∪ take A L u, u.2 \ mark A L u)

theorem token (h : (Among A L u).Nonempty) : mark A L u ⊆ u.2 := by
  intro v hv
  obtain ⟨hv,hm⟩ := mem_sdiff.mp hv
  exact (mem_union.mp ((take_mem h).2.1 hv)).resolve_left hm

theorem pass_preserve (h : (Among A L u).Nonempty) :
    (pass A L u).1 ∪ (pass A L u).2 = u.1 ∪ u.2 := by
  have hp := (take_mem h).2.1
  unfold pass mark
  ext v
  have hv : v ∈ take A L u → v ∈ u.1 ∪ u.2 := fun p => hp p
  simp only [mem_union,mem_sdiff] at *
  tauto

theorem pass_take (hd : Down L) (h : (Among A L u).Nonempty) :
    take A L (pass A L u) = take A L u := by
  apply take_same h
  · obtain ⟨hm,hf,hl⟩ := take_mem h
    refine ⟨hm,by rw [pass_preserve h]; exact hf,?_⟩
    simpa [pass] using hl
  · intro E he
    obtain ⟨ha,he,hs⟩ := he
    rw [pass_preserve h] at he
    exact ⟨ha,he,hd E (union_subset_union (subset_union_left (s₂ := take A L u)) Subset.rfl) hs⟩

end Shadow

end
end Flagship.Containers.Routing
