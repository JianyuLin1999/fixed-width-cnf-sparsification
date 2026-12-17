import GuardConnect

/-!
# Disjoint variable blocks each require an extra clause
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


variable {c : V → I} {i : I}

def Single (c : V → I) (i : I) (E : Finset V) := ∀ v ∈ E, c v = i

omit [Fintype V] in
theorem only_edge (hu : ∀ E ∈ H, E.card = k) (hk : 2 ≤ k)
    (hc : ∀ U ∈ H, ∃ j, Single c j U) (hE : E ∈ H) (he : Single c i E)
    {v : V} (hv : c v ≠ i) (hU : U ∈ H) (hs : U ⊆ insert v E) : U = E := by
  obtain ⟨j,hj⟩ := hc U hU
  have hx : ∃ x ∈ U, x ≠ v := by
    by_contra! h
    have h' : U ⊆ {v} := fun x hx => mem_singleton.mpr (h x hx)
    have h₀ := card_le_card h'
    rw [hu U hU,card_singleton] at h₀
    omega
  obtain ⟨x,hx,hx'⟩ := hx
  have h : j = i := (hj x hx).symm.trans (he x ((mem_insert.mp (hs hx)).resolve_left hx'))
  have hn : v ∉ U := fun hv' => hv ((hj v hv').trans h)
  exact eq_of_subset_of_card_le
    (fun y hy => (mem_insert.mp (hs hy)).resolve_left (fun h => hn (h ▸ hy)))
    (by rw [hu E hE,hu U hU])

theorem has_terminal (hu : ∀ E ∈ H, E.card = k) (hk : 2 ≤ k)
    (hc : ∀ U ∈ H, ∃ j, Single c j U)
    (ha : Anchored H A f) (hE : E ∈ H) (he : Single c i E) : ∃ U ∈ A, Single c i U := by
  by_contra! hn
  let Z := univ.filter fun v => c v = i
  have hz (U : Finset V) : U ⊆ Z ↔ Single c i U := by simp [Z,Single,subset_iff]
  apply ha.2.2 Z _ (fun U hU h => hn U hU ((hz U).mp h)) E hE ((hz E).mpr he)
  intro U hU hs
  have hh := (hz U).mp hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hv
  have h₁ := fun W (hW : W ∈ H) => only_edge hu hk hc hU hh hv hW
  apply ha.2.2 (insert (f U) U) _ _ U hU (subset_insert _ _)
  · intro W hW hw
    rw [h₁ W hW hw]
    exact mem_insert_self _ _
  intro W hW hw
  exact hn W hW ((h₁ W (ha.1 hW) hw).symm ▸ hh)

theorem lower [Nonempty V] [Fintype I] (hu : ∀ E ∈ H, E.card = k) (hk : 2 ≤ k)
    (hc : ∀ U ∈ H, ∃ j, Single c j U)
    (hl : ∀ i, ∃ U ∈ H, Single c i U) (h : Exact H F) :
    H.card + Fintype.card I ≤ F.card := by
  obtain ⟨A,f,ha,hh⟩ := extract hu h
  have ht : ∀ i, ∃ U ∈ A, Single c i U := by
    intro i
    obtain ⟨E,hE,he⟩ := hl i
    exact has_terminal hu hk hc ha hE he
  choose g hg hg' using ht
  have hi : Function.Injective g := by
    intro i j he
    have hn : (g i).Nonempty := card_pos.mp (by rw [hu _ (ha.1 (hg i))]; omega)
    obtain ⟨v,hv⟩ := hn
    exact (hg' i v hv).symm.trans (hg' j v (he ▸ hv))
  refine le_trans (Nat.add_le_add_left ?_ _) hh
  rw [←card_univ,←card_image_of_injective _ hi]
  exact card_le_card (image_subset_iff.mpr (fun i _ => hg i))

end
end Robust.Guards
