import SpectrumVolume

/-!
# At a heavy vertex each opposite pair loses one edge
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

structure Network (x : Fin 5 → Fin 5 → ℝ) (b : ℝ) : Prop where
  sym : ∀ i j, x i j = x j i
  diag : ∀ i, x i i = 0
  cap : ∀ i j, i ≠ j → x i j ≤ b
  degree : ∀ i, ∑ j, x i j ≤ 1 + b
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < x j k → x i j + x i k ≤ b

variable {x : Fin 5 → Fin 5 → ℝ}

theorem Network.rename (h : Network x b) (e : Equiv.Perm (Fin 5)) :
    Network (fun i j => x (e i) (e j)) b := by
  refine ⟨fun _ _ => h.sym _ _,fun _ => h.diag _,
    fun _ _ h₁ => h.cap _ _ (e.injective.ne h₁),?_,?_⟩
  · intro i
    rw [Equiv.sum_comp e]
    exact h.degree _
  exact fun _ _ _ hij hik hjk => h.triangle _ _ _
    (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)

theorem Network.opposite (h : Network x b) (i j k l : Fin 5)
    (hij : i ≠ j) (hkl : k ≠ l) (hi : 0 ≠ i) (hj : 0 ≠ j) (hk : 0 ≠ k) (hl : 0 ≠ l)
    (ht : 2*b < x 0 i + x 0 j + x 0 k + x 0 l) :
    x i j + x k l ≤ b := by
  by_cases hp : 0 < x i j
  · by_cases hp' : 0 < x k l
    · linarith [h.triangle _ _ _ hi hj hij hp,h.triangle _ _ _ hk hl hkl hp']
    linarith [h.cap _ _ hij]
  linarith [h.cap _ _ hkl]

theorem Network.heavy_zero (h : Network x b) (hd : 2*b < ∑ j, x 0 j) :
    (∑ i, ∑ j, x i j) ≤ 2*(1+4*b) := by
  have h₀ := h.degree 0
  rw [Fin.sum_univ_five,h.diag] at hd h₀
  have h₁ := h.opposite 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by linarith)
  have h₂ := h.opposite 1 3 2 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by linarith)
  have h₃ := h.opposite 1 4 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by linarith)
  simp only [Fin.sum_univ_five,h.diag]
  linarith [h.sym 0 1,h.sym 0 2,h.sym 0 3,h.sym 0 4,h.sym 1 2,h.sym 1 3,h.sym 1 4,
    h.sym 2 3,h.sym 2 4,h.sym 3 4]

end
end Flagship.Containers.Routing.Precision.Spectrum
