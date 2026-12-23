import KeepExample

/-!
# Optimality of the uniform insertion price at every rank and deletion probability
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

abbrev Site (k : ℕ) := Option (Bool × Fin k)

def arm (k : ℕ) (b : Bool) : Finset (Site k) :=
  insert none (univ.image fun i : Fin k => some (b,i))

theorem arm_size (k : ℕ) (b : Bool) : (arm k b).card = k + 1 := by
  have h : Injective (fun i : Fin k => some (b,i)) := fun i j he => by simpa using he
  rw [arm,card_insert_of_notMem (by simp),card_image_of_injective _ h]
  simp

theorem meet_arms (k : ℕ) : arm k false ∩ arm k true = {none} := by
  ext v
  cases v with
  | none => simp [arm]
  | some x =>
    rcases x with ⟨b,i⟩
    cases b <;> simp [arm]

theorem optimal (hk : 0 < k) (hd : 0 < d) (hd' : d ≤ 1)
    (h : ∀ H : Graph (Site k), ∀ W, Based H W → (∀ E ∈ H, E.card ≤ k + 1) →
      atPrice H W d x ≤ gap H W (fun _ => 1) (fun _ => d) (fun _ => 1)) :
    x ≤ Transversal.activity d k := by
  by_contra! hlt
  let E := arm k false
  let F := arm k true
  have he : E.card = k+1 := arm_size ..
  have hf : F.card = k+1 := arm_size ..
  have hb : Based {E,F} (E ∪ F) := by
    intro A ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨card_pos.mp (by omega),subset_union_left⟩
    exact ⟨card_pos.mp (by omega),subset_union_right⟩
  have hr : ∀ A ∈ ({E,F} : Graph (Site k)), A.card = k+1 := by
    simp [he,hf]
  obtain ⟨hl,ht⟩ := overlap hk he hf (meet_arms k)
  have hh := h _ _ hb (fun A hA => (hr A hA).le)
  rw [at_price_linear hb hl hr] at hh
  exact hh.not_gt (strict ht hd (Transversal.activity_nn hd.le hd' k) hlt)

end
end Flagship.Containers.Routing.Persistence
