import PermCount

/-!
# The conditional falling factorial bound
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι V : Type*} [Fintype V] [DecidableEq V] {W S T : Finset V} {f g : V → Fin m} {v : V}
variable {O : Finset (V → Fin m)} {A : ι → Finset V} {Y : ι → V → Fin m} {I J : Finset ι}

omit [Fintype V] in
theorem pin_count (ho : ∀ g ∈ O, Set.InjOn g S) (hs : stable O S f) :
    m.descFactorial S.card*(O.filter (fixedAt S f)).card ≤ O.card := by
  induction S using Finset.induction_on with
  | empty => simpa only [card_empty, Nat.descFactorial_zero,one_mul] using
      (card_filter_le O (fixedAt ∅ f))
  | @insert v S hv ih =>
    rw [card_insert_of_notMem hv,Nat.descFactorial_succ,mul_comm (m-_),mul_assoc]
    refine (Nat.mul_le_mul_left _ (pin_step hv ho hs)).trans ?_
    exact ih (fun g hg => (ho g hg).mono (coe_subset.mpr (subset_insert ..)))
      (fun g hg x hx => hs g hg _ (mem_insert_of_mem hx))

def away (A : ι → Finset V) (Y : ι → V → Fin m) (i j : ι) : Prop :=
  Disjoint (A i) (A j) ∧ Disjoint ((A i).image (Y i)) ((A j).image (Y j))

theorem pin_avoid {i : ι} (hi : A i ⊆ W)
    (hj : ∀ j ∈ J, A j ⊆ W ∧ away A Y i j) :
    let O := good (space W m) (pin A Y) J
    m.descFactorial (A i).card * (O.filter (pin A Y i)).card ≤ O.card := by
  refine pin_count (fun g hg => (mem_filter.mp (mem_filter.mp hg).1).2.mono
    (coe_subset.mpr hi)) ?_
  intro g hg v hv he b
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
  rw [←he]
  refine mem_filter.mpr ⟨turn_mem h₁ _ _,?_⟩
  intro j h
  obtain ⟨h',hd,ht⟩ := hj j h
  have hy : g v ∈ (A i).image (Y i) := mem_image.mpr ⟨v,hv,he.symm⟩
  exact turn_not h' (hi hv) (mem_filter.mp h₁).2 (disjoint_left.mp hd hv)
    (disjoint_left.mp ht hy) (h₂ j h) b

end
end Flagship.Containers.Routing.Universality.Pivot
