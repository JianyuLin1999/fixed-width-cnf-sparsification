import PivotalCore

/-!
# The pivotal change of variables with a specified difference
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

def opens (H : Graph V) (X F : Finset V) := Legal H X ∧ F ∈ live H X
def pointed (H : Graph V) (Z F : Finset V) := F.Nonempty ∧ F ⊆ core H Z

theorem swap (hb : Based H W) (w : ℝ) (F : Finset V) (x : ℝ) :
    (∑ X ∈ W.powerset, if opens H X F then w^X.card * (w^F.card * x) else 0)
     = ∑ Z ∈ W.powerset, if pointed H Z F then w^Z.card * x else 0 := by
  rw [← sum_filter,← sum_filter]
  apply sum_bij' (fun X _ => X ∪ F) (fun Z _ => Z \ F)
  · intro X h
    obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨_,hn,hf⟩ := enter h₁ h₂
    obtain ⟨E,he,rfl⟩ := (lives h₂).1
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hx)
      (sdiff_subset.trans (hb E he).2)),hn,hf⟩
  · intro Z h
    obtain ⟨hz,hn,hs⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hz)),
      (leave hn hs).2⟩
  · intro X h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
    exact union_sdiff_cancel_right (enter h₁ h₂).1
  · intro Z h
    obtain ⟨_,hn,hs⟩ := mem_filter.mp h
    exact sdiff_union_of_subset (leave hn hs).1
  · intro X h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
    rw [card_union_of_disjoint (enter h₁ h₂).1,pow_add,mul_assoc]

theorem opens_row (hb : Based H W) (v : ℝ) (f : Finset V → ℝ) (X : Finset V) :
    (∑ F ∈ W.powerset, if opens H X F then v * f F else 0)
      = v * (okay H X * ∑ F ∈ live H X, f F) := by
  by_cases h : Legal H X
  · have h₁ : W.powerset.filter (opens H X) = live H X := by
      ext F
      simp only [mem_filter,mem_powerset,opens,h,true_and]
      exact and_iff_right_of_imp fun hf => by
        obtain ⟨E,he,rfl⟩ := (lives hf).1
        exact sdiff_subset.trans (hb E he).2
    rw [←sum_filter,h₁,← mul_sum,okay,if_pos h,one_mul]
  simp [opens,h,okay]

end Pivotal

end
end Flagship.Containers.Routing
