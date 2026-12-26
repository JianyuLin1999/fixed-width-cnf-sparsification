import SplitFiniteObstruction

/-!
# Equivalence of the grid bound and a decidable test on finite simple graphs
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem reciprocal_grid (V : Type u) (hk : 0 < k) :
    OnGrid (fun _ : V => (1:ℝ)/k) k := by
  intro _
  exact ⟨1,by rw [mul_one_div,div_self (by positivity),Nat.cast_one]⟩

theorem DominatingIndependent.of_grid_test {R : V → V → Prop} {d : ℕ}
    {F : Finset (Finset V)} (h : DominatingIndependent W R k d F) (hk : 0 < k)
    (test : gridTest k) : F.card ≤ 2^(d/k) := by
  simpa using (h.family hk).of_grid_test (reciprocal_grid V hk) hk test
    (quotient_level hk d) univ

/-- All finite ranks of the k-grid assertion, with arbitrary finite selections
of labels in an arbitrary index type. -/
def GridAssertion (k : ℕ) : Prop :=
  ∀ {V I : Type} [DecidableEq V] {W : Finset V} {w : V → ℝ} {f : I → Finset V}
    {T : ℝ} {m : ℕ}, Family W w f T → OnGrid w k → T < m+1 →
      ∀ J : Finset I, J.card ≤ 2^m

/-- It suffices in the converse direction to allow simple graphs on initial
segments. -/
def SimpleDISAssertion (k : ℕ) : Prop :=
  ∀ {n d : ℕ} {R : Fin n → Fin n → Prop} {F : Finset (Finset (Fin n))},
    (∀ a, ¬ R a a) → (∀ a b, R a b → R b a) →
      DominatingIndependent univ R k d F → F.card ≤ 2^(d/k)

theorem GridAssertion.simple (hk : 0 < k) (ha : GridAssertion k) :
    SimpleDISAssertion k := by
  intro n d R F _ _ h
  simpa using ha (h.family hk) (reciprocal_grid (Fin n) hk) (quotient_level hk d) univ

theorem SimpleDISAssertion.test (hk : 0 < k) (ha : SimpleDISAssertion k) :
    gridTest k := by
  intro m n D h
  have hs : ∀ a b, a ≠ b ∧ avoidsTogether D a b → b ≠ a ∧ avoidsTogether D b a := by
    intro a b hr
    exact ⟨hr.1.symm,fun Y hY hb ha => hr.2 Y hY ha hb⟩
  have hh := ha (fun _ h => h.1 rfl) hs h.realization
  have ht : (k*(m.val+1)-1)/k < m.val+1 := by
    rw [Nat.div_lt_iff_lt_mul hk,mul_comm (m.val+1)]
    exact Nat.sub_lt (by positivity) (by decide)
  have he : D.card ≤ 2^m.val :=
    hh.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ ht))
  rw [h.1] at he
  omega

theorem gridTest_iff_assertion (hk : 0 < k) : gridTest k ↔ GridAssertion k := by
  constructor
  · intro test V I inst W w f T m h g ht J
    exact h.of_grid_test g hk test ht J
  exact fun h => SimpleDISAssertion.test hk (GridAssertion.simple hk h)

theorem gridTest_iff_simple (hk : 0 < k) : gridTest k ↔ SimpleDISAssertion k :=
  ⟨fun test => GridAssertion.simple hk ((gridTest_iff_assertion hk).mp test),
    fun h => SimpleDISAssertion.test hk h⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
