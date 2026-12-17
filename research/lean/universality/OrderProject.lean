import OrderImage

/-!
# Induced orders and Bernoulli marginals under any injection
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

theorem coin_part (ha : A ⊆ W) (p : ℝ) (g : Finset V → ℝ) :
    coin W p (fun G => g (G ∩ A)) = coin A p g := by
  induction W using Finset.induction_on generalizing A g with
  | empty =>
    have r : A = ∅ := subset_empty.mp ha
    subst A
    simp [coin]
  | @insert v W hv ih =>
    rw [coin_insert hv]
    by_cases h : v ∈ A
    · have hb : A.erase v ⊆ W := by
        intro x hx
        exact (mem_insert.mp (ha (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have he (G : Finset V) (hg : G ⊆ W) : G ∩ A = G ∩ A.erase v := by
        ext y
        simp only [mem_inter,mem_erase]
        exact ⟨fun z => ⟨z.1,fun q => hv (hg (q ▸ z.1)),z.2⟩,fun z => ⟨z.1,z.2.2⟩⟩
      refine Eq.trans ?_ (show coin A p g = _ by
        conv_lhs => rw [←insert_erase h,coin_insert (notMem_erase v A)]).symm
      rw [←ih hb g,←ih hb (fun X => g (insert v X))]
      exact congrArg₂ (· + ·) (congrArg ((1-p) * ·) (coin_match p fun G hg => by rw [he G hg]))
        (congrArg (p * ·) (coin_match p fun G hg => by rw [insert_inter_of_mem h,he G hg]))
    have hb : A ⊆ W := by
      intro x hx
      exact (mem_insert.mp (ha hx)).resolve_left fun q => h (q ▸ hx)
    simp only [insert_inter_of_notMem h,ih hb]
    ring

def project (W : Finset V) (g : V → U) (X : Finset U) := W.filter (fun e => g e ∈ X)
def projPath (W : Finset V) (g : V → U) (D : Finset (Finset U)) :=
  D.image (project W g)

theorem project_image {g : V → U} (hg : Injective g) (hs : S ⊆ W) :
    project W g (S.image g) = S := by
  ext v
  simp [project,mem_image,hg.eq_iff,
    and_iff_right_of_imp (show v ∈ S → v ∈ W from fun h => hs h)]

omit [DecidableEq V] in
theorem project_inter (g : V → U) (W : Finset V) (X : Finset U) :
    project W g (X ∩ W.image g) = project W g X := by
  ext v
  simp only [project,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_image_of_mem _ h.1⟩⟩

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
