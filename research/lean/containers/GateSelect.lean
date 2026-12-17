import GateChannel

/-!
# A monotone set of designated leaves and its local cost
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

def countOn (U : Finset V) (X : Finset V) : ℝ := (U ∩ X).card

def amount (F : Finset V → Finset V) (X : Finset V) : ℝ := (F X).card

structure Designates (P : Finset V → Prop) (U : Finset V) (F : Finset V → Finset V) : Prop where
  inside : ∀ X, F X ⊆ X
  localize : Only U F
  up : Monotone F
  exactness : ∀ X, F X = ∅ ↔ P X

def Response (W : Finset V) (a : ℝ) (P : Finset V → Prop) (U : Finset V) :=
  ∃ F, Designates P U F ∧
    accept W a P * law W a (amount F) ≤ saving W a P (countOn U)

theorem Only.count (h : Only U F) : Only U (amount F) := by
  intro v hv X
  simp only [amount,h v hv]

theorem count_local (U : Finset V) : Only U (countOn U) := by
  intro v hv X
  have he : U ∩ insert v X = U ∩ X := by
    ext w
    by_cases hw : w = v <;> simp [hw,hv]
  rw [countOn,he]
  rfl

theorem Designates.price (h : Designates P U F) (ha : 0 ≤ a) (W : Finset V) :
    ∃ w, 0 ≤ w ∧ law W a (blockPrice P w) = law W a (amount F) := by
  let R := fun X => ¬P X
  let m := law W a (amount F)
  have hm : 0 ≤ m := by
    simpa only [law_const] using law_mono ha (W:=W) (f:=fun _ => 0)
      (g:=amount F) (fun X _ => Nat.cast_nonneg _)
  have hh (w : ℝ) : law W a (blockPrice P w) = w * accept W a R := by
    have hb : blockPrice P w = fun X => w * testFn R X := by
      funext X
      by_cases hp : P X <;> simp [blockPrice,hp,R,testFn]
    rw [hb,law_scale]
    rfl
  rcases (accept_nonneg ha W R).eq_or_lt with ht | ht
  · refine ⟨0,le_rfl,?_⟩
    have hle : m ≤ law W a (blockPrice P W.card) := by
      refine law_mono ha fun X hx => ?_
      by_cases hp : P X
      · simp [blockPrice,amount,(h.exactness X).mpr hp,hp]
      rw [blockPrice,if_neg hp]
      exact Nat.cast_le.mpr (card_le_card ((h.inside X).trans hx))
    rw [hh,←ht,mul_zero] at hle
    rw [hh,zero_mul]
    exact le_antisymm hm hle
  refine ⟨m / accept W a R,div_nonneg hm ht.le,?_⟩
  rw [hh,div_mul_cancel₀ _ ht.ne']


end
end Flagship.Containers.Routing
