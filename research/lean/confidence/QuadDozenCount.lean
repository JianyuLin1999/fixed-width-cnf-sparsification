import ThirtyThreeSpectrum

/-!
# A common fifteen-label test for two or three twelve-rows
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S : Finset I} {i j k : I}

namespace QuadDozen

/-- Given two twelve-rows covering all labels, any third row of size
at least eleven must contain their symmetric difference. This leaves
at most one such row. Removing two points of the common seven need
only account for that one exception. -/
theorem fifteen {D : Finset I → Prop}
    (hn : N.card = 17) (hp : P.card = 12) (hr : R.card = 12) (he : P ∪ R = N)
    (hs : ∀ A, D A → A ⊆ N) (hb : ∀ A, D A → A.card ≤ 12)
    (hm : ∀ A B, D A → D B → A ≠ B → (A ∩ B).card ≤ 8)
    (hu : ∀ A, D A → 11 ≤ A.card → A ≠ P → A ≠ R → P ∪ A = N ∧ R ∪ A = N) :
    ∃ F ⊆ N, F.card = 15 ∧ ∀ A, D A → (F ∩ A).card ≤ 10 := by
  let U := P ∩ R
  let V := N \ U
  have hU : U ⊆ N := by rw [←he];exact inter_subset_left.trans subset_union_left
  have eU : U.card = 7 := by
    have h := card_union_add_card_inter P R
    rw [he] at h
    unfold U
    omega
  have eV : V.card = 10 := by unfold V;rw [card_sdiff_of_subset hU,hn,eU]
  let E := fun A => D A ∧ 11 ≤ A.card ∧ A ≠ P ∧ A ≠ R
  have hv (A) (hA : E A) : V ⊆ A := by
    obtain ⟨ha,hb⟩ := hu A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    by_contra hx
    exact hn (mem_inter.mpr ⟨(mem_union.mp (ha.symm ▸ hi)).resolve_right hx,
      (mem_union.mp (hb.symm ▸ hi)).resolve_right hx⟩)
  obtain ⟨X,hX,eX,hm'⟩ : ∃ X ⊆ U, X.card = 2 ∧ ∀ A, E A → U ∩ A ⊆ X := by
    by_cases h : ∃ A, E A
    · obtain ⟨A,hA⟩ := h
      have ha : (U ∩ A).card ≤ 2 := by
        have hs' : A \ U = V := Subset.antisymm (sdiff_subset_sdiff (hs A hA.1) Subset.rfl)
          (fun _ hi => mem_sdiff.mpr ⟨hv A hA hi,(mem_sdiff.mp hi).2⟩)
        have hv' : (A \ U).card = 10 := hs'.symm ▸ eV
        rw [card_sdiff] at hv'
        have := hb A hA.1
        omega
      obtain ⟨X,ha',hx,ex⟩ := exists_subsuperset_card_eq inter_subset_left ha (by omega)
      refine ⟨X,hx,ex,fun B hB => ?_⟩
      have heq : A = B := by
        by_contra hne
        have := (card_le_card (subset_inter (hv A hA) (hv B hB))).trans (hm A B hA.1 hB.1 hne)
        omega
      exact heq ▸ ha'
    obtain ⟨X,hx,ex⟩ := exists_subset_card_eq (show 2 ≤ U.card by omega)
    exact ⟨X,hx,ex,fun A hA => False.elim (h ⟨A,hA⟩)⟩
  have hx : X ⊆ N := hX.trans hU
  refine ⟨N \ X,sdiff_subset,by rw [card_sdiff_of_subset hx,hn,eX],fun A hA => ?_⟩
  have hsmall (ht : X ⊆ A) : ((N \ X) ∩ A).card ≤ 10 := by
    have he : (N \ X) ∩ A ⊆ A \ X := by
      intro i hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp hi).2,(mem_sdiff.mp (mem_inter.mp hi).1).2⟩
    refine (card_le_card he).trans ?_
    rw [card_sdiff_of_subset ht,eX]
    have := hb A hA
    omega
  by_cases ha : A.card ≤ 10
  · exact (card_le_card inter_subset_right).trans ha
  by_cases ha' : A = P
  · exact hsmall (ha'.symm ▸ hX.trans inter_subset_left)
  by_cases ha'' : A = R
  · exact hsmall (ha''.symm ▸ hX.trans inter_subset_right)
  refine (card_le_card (show (N \ X) ∩ A ⊆ V from ?_)).trans_eq eV
  intro i hi
  obtain ⟨hi,ha₀⟩ := mem_inter.mp hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hi,fun ht => hn
    (hm' A ⟨hA,by omega,ha',ha''⟩ (mem_inter.mpr ⟨ht,ha₀⟩))⟩

end QuadDozen

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
