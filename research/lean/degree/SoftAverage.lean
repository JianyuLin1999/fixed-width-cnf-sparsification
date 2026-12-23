import SoftLimit

/-!
# A probability distribution on edges and fractional decompositions
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- A positive linear functional carried by the indicated family of edges. -/
structure Average (H : Graph V) where
  eval : (Finset V → ℝ) →ₗ[ℝ] ℝ
  one : eval (fun _ => 1) = 1
  mono : ∀ {f g}, (∀ E ∈ H, f E ≤ g E) → eval f ≤ eval g

def flag (A : Graph V) (E : Finset V) : ℝ := if E ∈ A then 1 else 0

theorem flag_le (A : Graph V) (E : Finset V) : flag A E ≤ 1 := by
  unfold flag
  split <;> norm_num

def Rare (μ : Average H) (q b : ℝ) (n : ℕ) :=
  ∀ A ⊆ H, Limited A q b → n*μ.eval (flag A) ≤ 1 + 1/(1+b)

def point (he : E ∈ H) : Average H where
  eval := LinearMap.proj E
  one := rfl
  mono h := h E he

theorem rare_one (μ : Average H) (q : ℝ) (hb : 0 ≤ b) : Rare μ q b 1 := by
  intro A _ _
  have h := μ.mono (g:=fun _ => 1) (fun E _ => flag_le A E)
  rw [μ.one] at h
  rw [Nat.cast_one,one_mul]
  exact h.trans (le_add_of_nonneg_right (by positivity))

end
end Flagship.Containers.Routing.Soft.Families
