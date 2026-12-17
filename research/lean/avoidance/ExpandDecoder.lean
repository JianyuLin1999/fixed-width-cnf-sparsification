import ExpandQuery

/-!
# Branch recovery using only the unordered fingerprint
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem fork (hq : 0 ≤ q) (hd : 0 ≤ δ) (hw : X ⊆ W)
    (hc : D*X.card + X.card + (after K W X).card < W.card)
    (hy : Routes (residual K X (after K W X)) (residual H X (after K W X))
      (after K W X) q δ D)
    (hn : Routes (insert X K) H W q δ D) : Routes K H W q δ D := by
  obtain ⟨f,g,hy⟩ := hy
  obtain ⟨j,u,hn⟩ := hn
  refine ⟨fun I => if X ⊆ I then X ∪ f (I \ X) else j I,
    fun S => if X ⊆ S then X ∪ g (S \ X) else u S,fun I hi hl => ?_⟩
  dsimp only
  by_cases h : X ⊆ I
  · obtain ⟨hh,hk⟩ := yes_legal hi hl h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hy _ hh hk
    have h' : Disjoint X (f (I \ X)) :=
      disjoint_of_subset_right h₁ disjoint_sdiff_self_right
    have he : (X ∪ f (I \ X)) \ X = f (I \ X) := by
      rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr Subset.rfl,empty_union,sdiff_eq_self_of_disjoint h'.symm]
    rw [if_pos h,if_pos subset_union_left,he]
    refine ⟨union_subset h (h₁.trans sdiff_subset),cut.mp h₂,
      union_subset hw (h₃.trans sdiff_subset),?_,lift_cost hq hd h₃ h₅⟩
    rw [card_union_of_disjoint h',Nat.cast_add]
    have hu : ((X ∪ g (f (I \ X))).card:ℝ) ≤ X.card + (g (f (I \ X))).card :=
      by exact_mod_cast card_union_le _ _
    linarith
  · have hx : Legal (insert X K) I := by
      intro E he
      rcases mem_insert.mp he with rfl|he
      · exact h
      · exact hl E he
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hn I hi hx
    rw [if_neg h,if_neg (fun hs => h (hs.trans h₁))]
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem propagate (hg : Protects K H W) (hw : X ⊆ W) (hu : U ⊆ W) :
    Protects (residual K X U) (residual H X U) U := by
  intro Y hy hl
  exact (residual_legal hy).mpr
    (hg _ (union_subset hw (hy.trans hu)) ((residual_legal hy).mp hl))

end
end Flagship.Containers.Routing.Expansion
