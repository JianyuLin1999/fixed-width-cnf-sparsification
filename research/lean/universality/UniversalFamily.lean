import ProductRounds

/-!
# A conditional union bound for simultaneous coverage
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

variable {ι : Type*} {L : Finset ι} {A : ι → Graph V}

def rest (G : Graph V) (X : Finset V) := G.image fun E => E \ X

def misses (L : Finset ι) (A : ι → Graph V) (X : Finset V) : ℝ :=
  if ∃ i ∈ L, Legal (A i) X then 1 else 0

def ready (L : Finset ι) (A : ι → Graph V) (q y : ℝ) (X : Finset V) : Prop :=
  ∀ i ∈ L, Heavy q y (rest (A i) X)

def defect (L : Finset ι) (A : ι → Graph V) (q y : ℝ) (X : Finset V) : ℝ :=
  if ready L A q y X then 0 else 1

omit [DecidableEq V] in
theorem misses_anti (L : Finset ι) (A : ι → Graph V) : Antitone (misses L A) := by
  intro X Y h
  unfold misses
  split
  next hy =>
    obtain ⟨i,hi,hl⟩ := hy
    rw [if_pos (show ∃ i ∈ L, Legal (A i) X from ⟨i,hi,hl.mono h⟩)]
  split <;> norm_num

theorem rest_legal : Legal (rest H X) Y ↔ Legal H (X ∪ Y) := by
  constructor
  · exact fun h E he hu => h (E \ X) (mem_image.mpr ⟨_,he,rfl⟩) (cut.mpr hu)
  intro h F hf hu
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  exact h E he (cut.mp hu)

theorem miss_bound (L : Finset ι) (A : ι → Graph V) (X Y : Finset V) :
    misses L A (X ∪ Y) ≤ ∑ i ∈ L, okay (rest (A i) X) Y := by
  have hn : ∀ i ∈ L, 0 ≤ okay (rest (A i) X) Y := by
    intro i _
    unfold okay;split <;> norm_num
  unfold misses
  split
  next h =>
    obtain ⟨i,hi,hl⟩ := h
    exact le_trans (by rw [okay,if_pos (rest_legal.mpr hl)]) (single_le_sum hn hi)
  exact sum_nonneg hn

omit [DecidableEq V] in
theorem coin_sum (L : Finset ι) (W : Finset V) (p : ℝ) (f : ι → Finset V → ℝ) :
    coin W p (fun Y => ∑ i ∈ L, f i Y) = ∑ i ∈ L, coin W p (f i) := by
  simp only [coin,mul_sum]
  rw [sum_comm]

end Sprinkle

end
end Flagship.Containers.Routing
