import PackedColumns

/-!
# Endpoint cases of the finite compiler

Unchanged formulas need no witnesses. An empty clause, if present,
suffices on its own, including for the uniqueness assertion.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} {p u k a m : ℕ} {F : CNF X}

theorem Realizes.more {b l : ℕ} (h : Realizes F k a m) (ha : a ≤ b) (hm : m ≤ l) :
    Realizes F k b l := by
  obtain ⟨Y,hY,G,hy,hg,hw,he,hu⟩ := h
  exact ⟨Y,hY,G,hy.trans ha,hg.trans hm,hw,he,hu⟩

theorem unchanged (hw : Width F k) (a : ℕ) : Realizes F k a F.card := by
  let f := fun C : Clause X => C.image (left (A:=Empty))
  let H := F.image f
  refine ⟨Empty,inferInstance,H,by simp,card_image_le,?_,?_,?_⟩
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hd
    exact card_image_le.trans (hw C hc)
  · ext x
    constructor
    · rintro ⟨y,hy⟩ C hc
      obtain ⟨r,hr,ht⟩ := hy _ (mem_image_of_mem f hc)
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
      exact ⟨l,hl,ht⟩
    intro h
    refine ⟨Empty.elim,?_⟩
    intro D hd
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hd
    obtain ⟨l,hl,ht⟩ := h C hc
    exact ⟨left l,mem_image_of_mem _ hl,ht⟩
  intro _ _ _ _ _ _
  funext e
  contradiction

theorem contradiction_case (he : ∅ ∈ F) (k a : ℕ) : Realizes F k a 1 := by
  refine ⟨Empty,inferInstance,{∅},by simp,by simp,?_,?_,?_⟩
  · simp [Width]
  · ext x
    apply iff_of_false
    · rintro ⟨y,hy⟩
      obtain ⟨l,hl,_⟩ := hy _ (mem_singleton_self _)
      exact notMem_empty _ hl
    intro h
    obtain ⟨l,hl,_⟩ := h _ he
    exact notMem_empty _ hl
  intro _ _ _ _ _ _
  funext e
  contradiction

theorem B_pos (n p : ℕ) : 1 ≤ B n p := by
  have h := single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ range (p+1) by simp)
  simpa only [B,Nat.choose_zero_right] using h

theorem compile_all [Fintype X] [Nonempty X] (hw : Width F k) (hk : 2 ≤ k)
    (hu : 0 < u) (hp : 0 < p) :
    Realizes F k (helpers (Fintype.card X) u p) (amount (Fintype.card X) F.card k u p) := by
  by_cases he : ∅ ∈ F
  · apply (contradiction_case he k _).more le_rfl
    have hn : 0 < Fintype.card X := Fintype.card_pos
    have hg : 0 < groups (Fintype.card X) u := Nat.div_pos (by omega) hu
    have hh : 0 < helpers (Fintype.card X) u p :=
      Nat.mul_pos hg (B_pos _ _)
    unfold amount
    omega
  exact compile hw hk hu hp he

end
end Flagship.Grouping
