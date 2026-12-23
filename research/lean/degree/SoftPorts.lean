import SoftSquare

/-!
# Distinct pairs identify both the copy and its edge
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable [Fintype V] {i j : Index l}

omit [Fintype V] in
theorem separate (h : i ≠ j) (E F : Finset V) :
    (entry i E ∩ entry j F).card ≤ 1 := by
  have hh : ∀ z ∈ entry i E ∩ entry j F,
      (z = left i E ∧ i.1 = j.1) ∨ (z = right i E ∧ i.2 = j.2) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    rcases mem_insert.mp h₁ with rfl|h₁
    · simp [entry,left,right,tag,mem_map] at h₂
      exact .inl ⟨rfl,h₂.2⟩
    rcases mem_insert.mp h₁ with rfl|h₁
    · simp [entry,left,right,tag,mem_map] at h₂
      exact .inr ⟨rfl,h₂.2⟩
    obtain ⟨v,_,rfl⟩ := mem_map.mp h₁
    rcases mem_insert.mp h₂ with he|h₂
    · cases he
    rcases mem_insert.mp h₂ with he|h₂
    · cases he
    obtain ⟨u,_,he⟩ := mem_map.mp h₂
    exact (h (congrArg Prod.fst (Sum.inr.inj he)).symm).elim
  refine card_le_one.mpr fun x hx0 y hy0 => ?_
  rcases hh x hx0 with ⟨rfl,hx⟩|⟨rfl,hx⟩ <;> rcases hh y hy0 with ⟨rfl,hy⟩|⟨rfl,hy⟩
  · rfl
  · exact (h (Prod.ext hx hy)).elim
  · exact (h (Prod.ext hy hx)).elim
  · rfl

theorem decode (h : center V l ∩ entry i E = center V l ∩ entry j F) :
    i = j ∧ E = F := by
  rw [on_center,on_center] at h
  have h₁ := h.le (mem_insert_self _ _)
  have h₂ := h.le (mem_insert_of_mem (mem_singleton_self _))
  simp only [left,right,mem_insert,mem_singleton,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    reduceCtorEq,false_or,or_false] at h₁ h₂
  exact ⟨Prod.ext h₁.2 h₂.2,h₁.1⟩

theorem card_center (V : Type) [Fintype V] [DecidableEq V] (l : ℕ) :
    (center V l).card = 2 * Fintype.card (Finset V) * l := by
  rw [center,card_image_of_injective _ Sum.inl_injective,card_univ]
  simp only [Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem card_index (l : ℕ) : Fintype.card (Index l) = l*l := by
  rw [Fintype.card_prod,Fintype.card_fin]

end
end Flagship.Containers.Routing.Soft.Families
