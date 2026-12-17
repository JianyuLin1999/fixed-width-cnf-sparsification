import HullGraphPrice

/-!
# A three-uniform test family with private vertices
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}

namespace Private
variable {s : ℕ}


abbrev I (s : ℕ) := Fin (s^3) × Fin (s^3)
abbrev J (s : ℕ) := I s × Fin (s^5)
abbrev Vtx (s : ℕ) := (Bool × Fin (s^3)) ⊕ J s

def baseSet (s : ℕ) : Finset (Vtx s) :=
  univ.image Sum.inl
def pair (i : I s) : Finset (Vtx s) :=
  {Sum.inl (false,i.1), Sum.inl (true,i.2)}
def tip (j : J s) : Vtx s := Sum.inr j
def triple (j : J s) : Finset (Vtx s) := insert (tip j) (pair j.1)
def family (s : ℕ) : Graph (Vtx s) := univ.image triple
def fee (s : ℕ) : ℝ := 1/(s:ℝ)^6

theorem pair_inj : Injective (pair (s:=s)) := by
  intro i j h
  have h₁ : Sum.inl (false,i.1) ∈ pair j := h ▸ mem_insert_self _ _
  have h₂ : Sum.inl (true,i.2) ∈ pair j := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp [pair] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem tip_in (j k : J s) : tip j ∈ triple k ↔ j = k := by simp [triple,pair,tip]
theorem triple_inj : Injective (triple (s:=s)) := by
  intro j k h
  exact (tip_in j k).mp (h ▸ (tip_in j j).mpr rfl)
theorem pair_card (i : I s) : (pair i).card = 2 := by simp [pair]
theorem triple_card (j : J s) : (triple j).card = 3 := by simp [triple,pair,tip]
theorem base_card (s : ℕ) : (baseSet s).card = 2*s^3 := by
  simp [baseSet,card_image_of_injective _ Sum.inl_injective]
theorem pair_count (s : ℕ) : (univ : Finset (I s)).card = s^6 := by
  simp [I]
  ring
theorem triple_count (s : ℕ) : (family s).card = s^11 := by
  rw [family,card_image_of_injective _ triple_inj]
  simp [J,I]
  ring
theorem uniform (s : ℕ) : ∀ E ∈ family s, E.card = 3 := by
  intro E he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact triple_card j

theorem cost (s : ℕ) (p : ℝ) : price (fun _ => p) (family s) = s^11*p^3 := by
  rw [price,sum_congr rfl (g:=fun _ => p^3) (fun E he => by rw [prod_const,uniform s E he]),
    sum_const,nsmul_eq_mul,triple_count,Nat.cast_pow]

theorem own (s : ℕ) : Covers (family s) (family s) :=
  ⟨fun E h => ⟨E,h,Subset.rfl⟩,fun E h =>
    ⟨card_pos.mp (by rw [uniform s E h];decide),E,h,Subset.rfl⟩⟩


end Private

end Growth
end
end Flagship.Containers.Fragments
