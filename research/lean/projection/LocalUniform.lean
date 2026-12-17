import ExactWidth

/-!
# Uniformity and occurrence of all physical coordinates of a block
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

open Robust.Cube

theorem base_uniform (hk : 2 ≤ k) :
    Uniform k (fun Z => Z ∈ bases r d g w l k) := by
  intro Z
  constructor
  · intro hz U hu _
    apply base_iff.mpr
    rcases base_iff.mp hz with h|h
    · exact Or.inl fun _ ha _ hb => h _ (hu ha) _ (hu hb)
    exact Or.inr ((card_le_card hu).trans_lt h)
  intro hh
  apply base_iff.mpr
  refine or_iff_not_imp_right.mpr fun h a ha b hb => ?_
  have hs : ({a,b} : Zeros r d g w l) ⊆ Z := insert_subset ha (singleton_subset_iff.mpr hb)
  have hc : ({a,b} : Zeros r d g w l).card ≤ k := by
    simpa only [card_singleton] using (card_insert_le a {b}).trans
      (show ({b} : Zeros r d g w l).card+1 ≤ k by simpa)
  obtain ⟨U,hu,hU,he⟩ := exists_subsuperset_card_eq hs hc (not_lt.mp h)
  have hok := (base_iff.mp (hh U hU he)).resolve_right (not_lt.mpr he.ge)
  exact hok a (hu (by simp)) b (hu (by simp))

theorem clash (hr : 0 < r) (hg : 0 < g) (hl : 0 < l) (a : Var r d g w l) :
    ∃ b, ¬Pair a b ∨ ¬Pair b a := by
  rcases a with (⟨(⟨i,z⟩|⟨p,i⟩),t⟩|⟨p,j⟩)
  · let u : Fin r := ⟨0,hr⟩
    exact ⟨.inl (.inr (pool z u,none),t),Or.inl fun h => by
      have : (none : Option (Fin w)) = some i := h.2.mpr rfl
      contradiction⟩
  · cases i with
    | none => exact ⟨.inr (p,⟨0,hg⟩),Or.inl fun h => h rfl rfl⟩
    | some i =>
      exact ⟨.inl (.inr (p,none),t),Or.inl fun h => by
        have hh := congrArg Prod.snd (Sum.inr.inj (h.1 rfl))
        contradiction⟩
  exact ⟨.inl (.inr (p,none),⟨0,hl⟩),Or.inr fun h => h rfl rfl⟩

theorem base_appears (hr : 0 < r) (hg : 0 < g) (hl : 0 < l) (hk : 2 ≤ k)
    (hv : k ≤ Fintype.card (Var r d g w l)) :
    Appears k (fun Z => Z ∈ bases r d g w l k) := by
  intro a
  obtain ⟨b,hb⟩ := clash hr hg hl a
  have ht := (card_insert_le a {b}).trans (show ({b} : Zeros r d g w l).card + 1 ≤ k by simpa)
  obtain ⟨U,hu,he⟩ := exists_superset_card_eq ht hv
  have ha := hu (show a ∈ ({a,b} : Zeros r d g w l) by simp)
  have hb' := hu (show b ∈ ({a,b} : Zeros r d g w l) by simp)
  refine ⟨U,ha,he,fun hh => ?_⟩
  have ho := (base_iff.mp hh).resolve_right (not_lt.mpr he.ge)
  exact hb.elim (fun h => h (ho a ha b hb')) (fun h => h (ho b hb' a ha))

def coreSet (b : Core r d g) : Zeros r d g w l := univ.image (point b)

theorem core_size (b : Core r d g) :
    (coreSet b : Zeros r d g w l).card = r := by
  rw [coreSet,card_image_of_injective _ (point_inj b),card_univ,Fintype.card_fin]

theorem label_iff {b : Core r d g} {Z : Zeros r d g w l} :
    b ∈ label Z ↔ coreSet b ⊆ Z := by simp [coreSet,label,subset_iff]

end
end Robust.Design
