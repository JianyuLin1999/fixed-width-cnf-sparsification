import GuardBlocks

/-!
# The exchange of one variable propagates reachability along an inconsistent pair
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


def Seen (B : Finset (Finset V)) (k : ℕ) (x : V) := ∃ E ∈ B, E.card = k ∧ x ∈ E

def Full (H : Finset (Finset V)) (k : ℕ) (x y : V) :=
  ∀ U : Finset V, U.card = k → x ∈ U → y ∈ U → U ∈ H

variable {x y : V}

omit [Fintype V] in
theorem exchange (hc : Closed H B) (hp : Full H k x y)
    (hx : Seen B k x) (he : E.card = k) (h₁ : x ∈ E) (h₂ : y ∈ E) : E ∈ B := by
  let P := B.filter fun U => U.card = k ∧ x ∈ U
  obtain ⟨W,hw,hk,hx'⟩ := hx
  have hn : P.Nonempty := ⟨W,mem_filter.mpr ⟨hw,hk,hx'⟩⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image P (fun U => (U ∩ E).card) hn
  obtain ⟨hu,hk',hx''⟩ := mem_filter.mp hU
  by_cases h : U = E
  · rwa [← h]
  obtain ⟨u,hu',he'⟩ := not_subset.mp (show ¬U ⊆ E from fun h' =>
    h (eq_of_subset_of_card_le h' (by rw [he,hk'])))
  have hh : ∃ v ∈ E, v ∉ U ∧ (y ∈ U ∨ y = v) := by
    by_cases hy : y ∈ U
    · obtain ⟨v,hv,hv'⟩ := not_subset.mp (show ¬ E ⊆ U from fun h' =>
        h (eq_of_subset_of_card_le h' (by rw [he,hk'])).symm)
      exact ⟨v,hv,hv',Or.inl hy⟩
    exact ⟨y,h₂,hy,Or.inr rfl⟩
  obtain ⟨v,hv,hv',hy⟩ := hh
  let D := insert v (U.erase u)
  have hD : D.card = k := by
    have h₀ := card_pos.mpr ⟨u,hu'⟩
    unfold D
    rw [card_insert_of_notMem,card_erase_of_mem hu'] <;>
      first | omega | exact fun h' => hv' (mem_of_mem_erase h')
  have hd : U ∩ E ⊆ D := fun z hz => mem_insert_of_mem (mem_erase.mpr
    ⟨fun heq => he' (heq ▸ (mem_inter.mp hz).2),(mem_inter.mp hz).1⟩)
  have hd' : x ∈ D := hd (mem_inter.mpr ⟨hx'',h₁⟩)
  have hm : D ∈ H := hp D hD hd' (hy.elim (fun h' => hd (mem_inter.mpr ⟨h',h₂⟩))
    (fun h' => mem_insert.mpr (Or.inl h')))
  have hD' : D ∈ B := by
    refine hc D hm U hu u ?_
    intro z hz
    by_cases h' : z = u
    · exact mem_insert.mpr (Or.inl h')
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h',hz⟩))
  have hs : U ∩ E ⊂ D ∩ E := by
    apply (ssubset_iff_of_subset (subset_inter hd inter_subset_right)).mpr
    exact ⟨v,mem_inter.mpr ⟨mem_insert_self _ _,hv⟩,fun h' => hv' (mem_inter.mp h').1⟩
  exact False.elim ((card_lt_card hs).not_ge (hmax D (mem_filter.mpr ⟨hD',hD,hd'⟩)))

theorem follow (hc : Closed H B) (hp : Full H k x y) (hx : Seen B k x)
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V) : Seen B k y := by
  have hu : ({x,y} : Finset V).card ≤ k := (card_insert_le _ _).trans (by simpa)
  obtain ⟨E,he,_,hd⟩ := exists_subsuperset_card_eq (subset_univ _) hu (by simpa)
  exact ⟨E,exchange hc hp hx hd (he (by simp)) (he (by simp)),hd,he (by simp)⟩

omit [Fintype V] in
theorem enter (hc : Closed H B) (hp : Full H k x y) (hx : Seen B k x)
    (hk : 2 ≤ k) (hh : E ∈ H) (he : E.card = k) (h₁ : x ∈ E) : E ∈ B := by
  by_cases h₂ : y ∈ E
  · exact exchange hc hp hx he h₁ h₂
  obtain ⟨z,hz,hz'⟩ := exists_mem_ne (show 1 < E.card by omega) x
  have hd : (insert y (E.erase z)).card = k := by
    rw [card_insert_of_notMem,card_erase_of_mem hz]
    · omega
    exact fun h => h₂ (mem_of_mem_erase h)
  have hh' := exchange hc hp hx hd (mem_insert_of_mem (mem_erase.mpr ⟨hz'.symm,h₁⟩))
    (mem_insert_self _ _)
  exact hc _ hh _ hh' y (insert_subset_insert y (erase_subset _ _))

end
end Robust.Guards
