import NineCount

/-!
# A large row meeting each four of the remaining five indices
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
private theorem possibilities :
    ∀ R ∈ ({4,5,6,7,8} : Set9).powerset, R.card ≤ 4 →
    2 < (({4,5,6,7} : Set9) ∩ R).card →
    R = {4,5,6,7} ∨
      R = {4,5,6,8} ∨
      R = {4,5,7,8} ∨
      R = {4,6,7,8} ∨
      R = {5,6,7,8} ∨
      R = {4,5,6} ∨
      R = {4,5,7} ∨
      R = {4,6,7} ∨
      R = {5,6,7} := by
  decide +kernel

theorem System.options (h : System H W w T f) (ha : Occurs f {0,1,2,3}) :
    Occurs f {4,5,6,7} ∨
      Occurs f {4,5,6,8} ∨
      Occurs f {4,5,7,8} ∨
      Occurs f {4,6,7,8} ∨
      Occurs f {5,6,7,8} ∨
      Occurs f {4,5,6} ∨
      Occurs f {4,5,7} ∨
      Occurs f {4,6,7} ∨
      Occurs f {5,6,7} := by
  let A : Set9 := {0,1,2,3}
  let B : Set9 := {4,5,6,7}
  have he : ∃ R, Occurs f R ∧ Disjoint A R ∧ 2 < (B ∩ R).card := by
    by_contra! hc
    have hb := h.bound (show A.Nonempty by decide +kernel)
    have hn := h.count ha (by decide +kernel) (show Disjoint B A by decide +kernel) hc
    rw [show A.card = 4 by decide +kernel,show level 4 = 2 by rfl] at hb
    rw [show B.card = 4 by decide +kernel] at hn
    push_cast at hb hn
    linarith [h.small]
  obtain ⟨R,hr,hd,hc⟩ := he
  have hs : R ⊆ {4,5,6,7,8} := by
    rw [show ({4,5,6,7,8} : Set9) = Aᶜ by decide +kernel]
    exact fun _ hi => mem_compl.mpr (disjoint_right.mp hd hi)
  rcases possibilities R (mem_powerset.mpr hs) (h.limit hr) hc with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat' first | exact hr | (left; exact hr) | right

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
