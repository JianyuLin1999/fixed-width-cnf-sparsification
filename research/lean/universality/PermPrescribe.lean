import AvoidInduct
import FallingLower

/-!
# Switching a prescribed value on the space of injections
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι V : Type*} [Fintype V] [DecidableEq V] {W S T : Finset V} {f g : V → Fin m} {v : V}
variable {O : Finset (V → Fin m)} {A : ι → Finset V} {Y : ι → V → Fin m} {I J : Finset ι}

def space (W : Finset V) (m : ℕ) :=
  univ.filter fun f : V → Fin m => Set.InjOn f W

def fixedAt (S : Finset V) (f g : V → Fin m) : Prop := ∀ x ∈ S, g x = f x

def pin (A : ι → Finset V) (Y : ι → V → Fin m) (i : ι) :=
  fixedAt (A i) (Y i)

def turn (a b : Fin m) (g : V → Fin m) : V → Fin m := Equiv.swap a b ∘ g

omit [Fintype V] [DecidableEq V] in
theorem turn_back (a b : Fin m) (g : V → Fin m) :
    turn a b (turn a b g) = g := by
  ext x
  simp [turn]

theorem turn_mem (hg : g ∈ space W m) (a b : Fin m) :
    turn a b g ∈ space W m := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact fun _ hx _ hy he => (mem_filter.mp hg).2 hx hy ((Equiv.swap a b).injective he)

omit [Fintype V] [DecidableEq V] in
theorem turn_not (hS : S ⊆ W) (hv : v ∈ W) (hh : Set.InjOn g W)
    (hd : v ∉ S) (hr : g v ∉ S.image f) (hn : ¬fixedAt S f g) (b : Fin m) :
    ¬fixedAt S f (turn (g v) b g) := by
  intro h
  refine hn fun x hx => ?_
  have he : Equiv.swap (g v) b (g x) = f x := h x hx
  have h₁ : g x ≠ g v := fun ee => hd (hh (hS hx) hv ee ▸ hx)
  have h₂ : g x ≠ b := by
    intro ee
    rw [ee,Equiv.swap_apply_right] at he
    exact hr (mem_image.mpr ⟨x,hx,he.symm⟩)
  rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at he

end
end Flagship.Containers.Routing.Universality.Pivot
