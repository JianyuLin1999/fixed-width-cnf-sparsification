import OrderProject

/-!
# The law of projected subgraphs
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

variable {g : V → U} {X : Finset U}

theorem coin_project (hg : Injective g) (hx : W.image g ⊆ X) (p : ℝ)
    (h : Finset V → ℝ) :
    coin X p (fun B => h (project W g B)) = coin W p h := by
  have he := coin_part hx p (fun E => h (project W g E))
  simp only [project_inter,coin_push hg] at he
  exact he.trans (coin_match p fun _ hs => congrArg h (project_image hg hs))

theorem mean_project (hg : Injective g) (hx : W.image g ⊆ X)
    (f : Finset (Finset V) → ℝ) :
    mean X (fun D => f (projPath W g D)) = mean W f := by
  have he := mean_part hx (fun D => f (projPath W g D))
  have hi (D : Finset (Finset U)) :
      projPath W g (part (W.image g) D) = projPath W g D := by
    simp [projPath,part,image_image,comp_def,project_inter]
  simp only [hi,mean_image hg] at he
  refine he.trans (mean_eq fun P hp => congrArg f ?_)
  rw [projPath,send,image_image]
  refine Eq.trans ?_ (show P.image id = P from image_id)
  exact image_congr fun S hs => project_image hg (hp.within hs)

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
