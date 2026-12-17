import OrderLabel

/-!
# Permutations supported on the set being ordered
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

def Local (W : Finset V) (σ : Equiv.Perm V) := ∀ v ∉ W, σ v = v

theorem Run.transitive (h : Run W P) (h' : Run W Q) :
    ∃ σ : Equiv.Perm V, Local W σ ∧ send σ P = Q := by
  obtain ⟨g,hg,ha,he⟩ := h.matching h' rfl
  let j := fun x : ↥W => (⟨g x,ha.subset (mem_image_of_mem g x.2)⟩ : ↥W)
  have hj : Bijective j := by
    refine ⟨fun x y hxy => Subtype.ext (hg x.2 y.2 (congrArg Subtype.val hxy)),?_⟩
    intro y
    have hy : y.val ∈ W.image g := by rw [ha];exact y.2
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hy
    exact ⟨⟨x,hx⟩,Subtype.ext hx'⟩
  let σ : Equiv.Perm V := Equiv.Perm.ofSubtype (p:=fun v => v ∈ W) (Equiv.ofBijective j hj)
  refine ⟨σ,fun _ hu => Equiv.Perm.ofSubtype_apply_of_not_mem _ hu,?_⟩
  exact Eq.trans (image_congr (s:=P) fun X hx => image_congr fun x hxx =>
    show σ x = g x from Equiv.Perm.ofSubtype_apply_of_mem _ (h.within hx hxx)) he

omit [DecidableEq V] in
theorem Local.inverse {σ : Equiv.Perm V} (h : Local W σ) : Local W σ.symm :=
  fun v hv => σ.symm_apply_eq.mpr (h v hv).symm

omit [DecidableEq V] in
theorem Local.extends {σ : Equiv.Perm V} (h : Local W σ) (hs : W ⊆ A) : Local A σ :=
  fun v hv => h v (fun h => hv (hs h))

theorem Local.image_eq {σ : Equiv.Perm V} (h : Local W σ) : W.image σ = W := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    by_contra hh
    exact hh (by rwa [σ.injective (h _ hh)])
  intro hv
  refine mem_image.mpr ⟨σ.symm v,?_,σ.apply_symm_apply _⟩
  by_contra hh
  exact hh (by rwa [σ.symm.injective (h.inverse _ hh)])

theorem unsend (σ : V ≃ U) (P : Finset (Finset V)) :
    send σ.symm (send σ P) = P := by
  simp [send,image_image,comp_def]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
