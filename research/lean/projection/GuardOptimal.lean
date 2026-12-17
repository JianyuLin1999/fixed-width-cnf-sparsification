import GuardReach

/-!
# The exact one-piece price of copying no input clause, even at unrestricted width
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


theorem optimal (hk : 2 ≤ k) (hw : 5 ≤ w) (ht : 1 ≤ t) :
    (∃ F : CNF (Board k t w),
      models F = models (original k t w) ∧ Disjoint F (original k t w) ∧
      (∀ C ∈ F, C.card = k+1) ∧ F.card = (original k t w).card+t) ∧
    ∀ F : CNF (Board k t w),
      models F = models (original k t w) → Disjoint F (original k t w) →
        (original k t w).card+t ≤ F.card := by
  let d := dim k w
  let D := solutions k d (choices d k) w (copies d k)
  have hu : Uniform k (fun Z => Z ∈ D) := solution_uniform hk
  have : Nonempty (Fin t) := ⟨⟨0,by omega⟩⟩
  have hs := board_shape hk hw
  have hd : 1 ≤ d := by
    have : 18*(k+1) ≤ d := hs.dp.1
    omega
  have hn : k < Fintype.card (cell k k w) := by
    have hh : k+1 ≤ height d k := hs.big.2.1.trans (Nat.le_self_pow (by omega) _)
    exact lt_of_lt_of_le hh hs.visible_ge
  obtain ⟨E,hE,hr⟩ := root_exists hk hw hd (choices_pos d k) (copies_pos d k) hn.le
  have he (G : CNF (Board k t w)) : Exact (forbidden k (layer (Fin t) D)) G ↔
      models G = models (original k t w) ∧ Disjoint G (original k t w) := by
    rw [Exact,indep (layer_uniform hu),original_models hk]
    rfl
  have h₁ (G : CNF (Board k t w)) (hG : Exact (forbidden k (layer (Fin t) D)) G) :
      (original k t w).card+t ≤ G.card := by
    have h := total hu hk hE hG
    rw [Fintype.card_fin] at h
    rw [original_size]
    exact h
  obtain ⟨G,hG,hW,hg⟩ := blocks (I:=Fin t) hu hn hE hr
  rw [Fintype.card_fin] at hg
  refine ⟨⟨G,((he G).mp hG).1,((he G).mp hG).2,hW,le_antisymm ?_ (h₁ G hG)⟩,
    fun F hh hh' => h₁ F ((he F).mpr ⟨hh,hh'⟩)⟩
  rw [original_size]
  exact hg

end
end Robust.Guards
