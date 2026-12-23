import WalkGroups
import WalkOne

/-!
# The probability that a block loses a row
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


namespace Gates
variable {j : ℕ} {i : Fin n} {u : Fin k} {T : Finset (Fin n)}

variable {b : Site n k → ℕ}

def broken (b : Site n k → ℕ) (i : Fin n) (u : Fin k) : Prop :=
  ∃ v ∈ block i u, b v = 0

def lossFlag (i : Fin n) (u : Fin k) (b : Site n k → ℕ) : ℝ :=
  if broken b i u then 1 else 0

theorem loss_formula (i : Fin n) (u : Fin k) (b : Site n k → ℕ) :
    lossFlag i u b = 1 - ∏ v ∈ block i u, passes 0 (b v) := by
  unfold lossFlag
  split
  next h =>
    obtain ⟨v,hv,hh⟩ := h
    rw [prod_eq_zero hv (by simp [passes,small,hh]),sub_zero]
  next h =>
    suffices (∏ v ∈ block i u, passes 0 (b v)) = 1 by rw [this,sub_self]
    exact prod_eq_one fun v hv => by
      have hn : b v ≠ 0 := fun he => h ⟨v,hv,he⟩
      simp [passes,small,hn]

theorem loss_mean (m : ℕ) (i : Fin n) (u : Fin k) :
    avg m (lossFlag i u) = 1-survival m ((u.val+1)*n) := by
  rw [show lossFlag i u = fun b => 1 - ∏ v ∈ block i u, passes 0 (b v)
    from funext (loss_formula i u),avg_sub]
  unfold avg counts
  rw [all_rows,live_mean,block_size]
  rfl

theorem loss_local (i : Fin n) (u : Fin k) :
    localTo (block i u) (lossFlag i u) := by
  intro b d h
  rw [loss_formula,loss_formula]
  exact congrArg (fun x : ℝ => 1-x)
    (prod_congr rfl fun v hv => by rw [h v hv])

theorem separate (i : Fin n) (u z : Fin k) (h : u ≠ z) :
    Disjoint (block i u) (block i z) := by
  refine disjoint_left.mpr fun v hv hz => ?_
  obtain ⟨x,-,rfl⟩ := mem_image.mp hv
  obtain ⟨y,-,he⟩ := mem_image.mp hz
  simp [leaf,h.symm] at he

def garden (k : ℕ) (i : Fin n) := (univ : Finset (Fin k)).biUnion (block i)

def collapse (m n k : ℕ) := ∏ u : Fin k, (1-survival m ((u.val+1)*n))

theorem loss_product (m : ℕ) (i : Fin n) :
    avg m (fun b => ∏ u : Fin k, lossFlag i u b) = collapse m n k := by
  rw [avg_product univ (separate i) (loss_local i)
      (fun u => 1-survival m ((u.val+1)*n)) (loss_mean m i),collapse]

end Gates

end
end Flagship.Containers.Routing.Half.Walk
