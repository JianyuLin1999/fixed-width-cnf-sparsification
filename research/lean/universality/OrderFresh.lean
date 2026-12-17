import OrderTransport

/-!
# Replacing one block of independent Bernoulli labels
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

theorem coin_blocks (h : Disjoint A B) (p : ℝ) (g : Finset V → ℝ) :
    coin (A ∪ B) p g = coin B p fun Z => coin A p fun X => g (X ∪ Z) := by
  induction B using Finset.induction_on generalizing g with
  | empty => simp [coin]
  | @insert v B hv ih =>
    obtain ⟨ha,h⟩ := disjoint_insert_right.mp h
    rw [union_insert,coin_insert (show v ∉ A ∪ B by simp [ha,hv]),coin_insert hv,
      ih h g,ih h (fun X => g (insert v X))]
    simp only [union_insert]

def fresh (A : Finset V) (p : ℝ) (g : Finset V → ℝ) (B : Finset V) :=
  coin A p fun X => g (X ∪ (B \ A))

def blind (A : Finset V) (g : Finset V → ℝ) := ∀ B, g (B \ A) = g B

theorem fresh_blind (A : Finset V) (p : ℝ) (g : Finset V → ℝ) :
    blind A (fresh A p g) := by
  intro B
  simp only [fresh,Finset.sdiff_idem]

theorem refresh (h : A ⊆ W) (p : ℝ) (g : Finset V → ℝ) :
    coin W p (fresh A p g) = coin W p g := by
  have he : Disjoint A (W \ A) := disjoint_left.mpr fun _ hy hx => (mem_sdiff.mp hx).2 hy
  conv_lhs => rw [←union_sdiff_of_subset h,coin_blocks he]
  conv_rhs => rw [←union_sdiff_of_subset h,coin_blocks he]
  refine coin_match _ fun Z hz => ?_
  have hZ := he.mono_right hz
  refine (coin_match (h:=fun _ => coin A p fun X => g (X ∪ Z)) p fun X hx => ?_).trans
    (coin_fixed A p _)
  have e : (X ∪ Z) \ A = Z := by
    apply Finset.ext
    intro t
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun q => q.1.resolve_left (fun u => q.2 (hx u)),
      fun u => ⟨.inr u,fun a => disjoint_left.mp hZ a u⟩⟩
  simp only [fresh,e]

theorem refresh_left (h : A ⊆ W) (p : ℝ) {f g : Finset V → ℝ} (hf : blind A f) :
    coin W p (fun B => f B * fresh A p g B) =
      coin W p (fun B => f B * g B) := by
  refine Eq.trans ?_ (refresh h p fun B => f B * g B)
  refine coin_match _ fun B _ => ?_
  simp only [fresh,←coin_factor]
  refine coin_match _ fun X hx => ?_
  have e : (X ∪ B \ A) \ A = B \ A := by
    apply Finset.ext
    intro t
    simp only [Finset.mem_sdiff,Finset.mem_union]
    grind
  rw [←hf (X ∪ B \ A),e,hf B]

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
