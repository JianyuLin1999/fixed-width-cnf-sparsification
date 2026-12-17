import PinBuffer

/-!
# Four families of restrictions in one permutation
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {I₁ I₂ I₃ I₄ : Finset (Ticket n r)}

def supported_on (W : Finset (Fin n)) (I : Finset (Ticket n r)) :=
  ∀ i ∈ I, i.1.Nonempty ∧ i.1 ⊆ W

def obeys (I : Finset (Ticket n r)) (π : Fin n → Fin r) :=
  ∀ i ∈ I, ¬fixedAt i.1 i.2 π

def loads (I : Finset (Ticket n r)) (x : ℝ) :=
  (∀ v, bill (atDom v) I ≤ x) ∧ (∀ u, bill (atRan u) I ≤ x)

theorem loads.join (hh : loads I x) (hh' : loads I' y) :
    loads (I ∪ I') (x+y) :=
  ⟨fun v => (bill_join ..).trans (add_le_add (hh.1 v) (hh'.1 v)),
   fun u => (bill_join ..).trans (add_le_add (hh.2 u) (hh'.2 u))⟩

theorem supported_on.join (hh : supported_on W I) (hh' : supported_on W I') :
    supported_on W (I ∪ I') :=
  fun i hi => (mem_union.mp hi).elim (hh i) (hh' i)

theorem loads.light (hh : loads I (1/8)) : Light Prod.fst Prod.snd I := by
  constructor
  · intro v
    convert hh.1 v using 1
    unfold bill Pivot.charge
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : v ∈ i.1 <;> simp [atDom,ha]
  intro a
  convert hh.2 a using 1
  unfold bill Pivot.charge
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a ∈ i.1.image i.2 <;> simp [atRan,ha]

theorem four (hr : 0 < r) (hw : W.card = r)
    (h₁ : supported_on W I₁) (l₁ : loads I₁ (1/32))
    (h₂ : supported_on W I₂) (l₂ : loads I₂ (1/16))
    (h₃ : supported_on W I₃) (l₃ : loads I₃ (1/64))
    (h₄ : supported_on W I₄) (l₄ : loads I₄ (1/64)) :
    ∃ π, Set.InjOn π W ∧ obeys I₁ π ∧ obeys I₂ π ∧ obeys I₃ π ∧ obeys I₄ π := by
  have h := (h₁.join h₂).join (h₃.join h₄)
  have l := (l₁.join l₂).join (l₃.join l₄)
  rw [show (1:ℝ)/32+1/16+(1/64+1/64)=1/8 by norm_num] at l
  obtain ⟨π,hπ,hk⟩ := permutation_lll hr hw h l.light
  exact ⟨π,hπ,fun _ hi => hk _ (mem_union_left _ (mem_union_left _ hi)),
    fun _ hi => hk _ (mem_union_left _ (mem_union_right _ hi)),
    fun _ hi => hk _ (mem_union_right _ (mem_union_left _ hi)),
    fun _ hi => hk _ (mem_union_right _ (mem_union_right _ hi))⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
