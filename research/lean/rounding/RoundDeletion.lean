import RoundUnit

/-!
# A lower bound by removing a vertex from each observed test
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem erase_tests (hg : Covers G H) (X : Finset V) :
    ∃ Y ⊆ X, (∀ E ∈ H, ¬E ⊆ Y) ∧ X.card ≤ Y.card + (within G X).card := by
  have h : ∀ S : ↥(within G X), S.val.Nonempty := fun S =>
    (hg.2 _ (mem_filter.mp S.property).1).1
  choose f hf using h
  let D := (within G X).attach.image f
  refine ⟨X \ D,sdiff_subset,?_,?_⟩
  · intro E he hs
    obtain ⟨S,hS,h₁⟩ := hg.1 E he
    have hm : S ∈ within G X := mem_filter.mpr ⟨hS,h₁.trans (hs.trans sdiff_subset)⟩
    let u : ↥(within G X) := ⟨S,hm⟩
    exact (mem_sdiff.mp (hs (h₁ (hf u)))).2 (mem_image.mpr ⟨u,mem_attach _ _,rfl⟩)
  have hd : D.card ≤ (within G X).card := card_image_le.trans_eq card_attach
  have hx := card_sdiff_add_card_inter X D
  exact hx.symm.le.trans (Nat.add_le_add_left
    ((card_le_card inter_subset_right).trans hd) _)

theorem observed (hw : ∀ S ∈ G, S ⊆ W) (p : V → ℝ) :
    mean W p (fun X => ((within G X).card:ℝ)) = price p G := by
  have he (X : Finset V) : ((within G X).card:ℝ) =
      ∑ S ∈ G, if S ⊆ X then 1 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [he]
  rw [linear]
  exact sum_congr rfl fun S h => present (hw S h) p

theorem sample_card (W : Finset V) (p : V → ℝ) :
    mean W p (fun X => (X.card:ℝ)) = ∑ v ∈ W, p v := by
  have he (X : Finset V) (h : X ∈ W.powerset) :
      (X.card:ℝ) = ∑ v ∈ W, if v ∈ X then 1 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp h)]
    simp
  refine Eq.trans (b:=mean W p fun X => ∑ v ∈ W, if v ∈ X then 1 else 0)
    (sum_congr rfl fun X h => congrArg (_ * ·) (he X h)) ?_
  rw [linear]
  exact sum_congr rfl fun v h => by
    simpa [product] using present (singleton_subset_iff.mpr h) p

end
end Flagship.Containers.Routing.Rounding
