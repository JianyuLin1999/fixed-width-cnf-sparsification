import PivotPhotos
import PermLemma

/-!
# Local sums of charges on a union of forbidden prescriptions
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


abbrev Ticket (n m : ℕ) := Finset (Fin n) × (Fin n → Fin m)
variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


def atDom (x : Fin n) (t : Ticket n m) : Prop := x ∈ t.1
def atRan (y : Fin m) (t : Ticket n m) : Prop := y ∈ t.1.image t.2

def bill (P : Ticket n m → Prop) (I : Finset (Ticket n m)) :=
  ∑ t ∈ I, if P t then fee m t.1.card else 0

theorem bill_nn (P : Ticket n m → Prop) (I : Finset (Ticket n m)) :
    0 ≤ bill P I := by
  apply sum_nonneg
  intro t _
  unfold fee
  split <;> positivity

theorem bill_join (P : Ticket n m → Prop) (I I' : Finset (Ticket n m)) :
    bill P (I ∪ I') ≤ bill P I + bill P I' := by
  rw [show bill P I + bill P I' = bill P (I ∪ I') + bill P (I ∩ I') from sum_union_inter.symm]
  exact le_add_of_nonneg_right (bill_nn ..)

theorem bill_over {ι : Type*} (P : Ticket n m → Prop) (L : Finset ι)
    (A : ι → Finset (Ticket n m)) :
    bill P (L.biUnion A) ≤ ∑ i ∈ L, bill P (A i) := by
  induction L using Finset.induction_on with
  | empty => simp [bill]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (bill_join ..).trans (add_le_add le_rfl ih)

def block (z : Fin m) (J : Host m) (C : Host n) : Finset (Ticket n m) :=
  (photos z C J).image (fun f => (vertices C,f))

theorem block_at (P : Ticket n m → Prop) (z : Fin m) (J : Host m) (C : Host n) :
    bill P (block z J C) =
      ((photos z C J).filter (fun f => P (vertices C,f))).card * fee m (vertices C).card := by
  unfold bill block
  rw [sum_image (by intro f _ g _ e;exact (Prod.mk.inj e).2)]
  simp only [←sum_filter,sum_const,nsmul_eq_mul]

theorem blocked {z : Fin m} (h : respects C J f) :
    ∃ i ∈ block z J C, fixedAt i.1 i.2 f := by
  have hm : f ∈ mapsInto C J := mem_filter.mpr ⟨mem_univ _,h⟩
  have hp : cutMap z (vertices C) f ∈ photos z C J := mem_image_of_mem _ hm
  exact ⟨_,mem_image_of_mem _ hp, fun _ hx => (cut_at hx z f).symm⟩

end
end Flagship.Containers.Routing.Universality.Pivot
