import RootSmall

/-!
# The empty template and the two one-sided tests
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

def enough (W : Finset (Fin n)) (C : Host n) (o : Fin n) (U T : Finset (Fin n))
    (p : ℝ) (K c : ℕ) (G : Host n) : Prop :=
  U.card * rootedMean W C p / lowerScale K c < amount (pushGraph C) (places W o U T) G

theorem low_any (hp : 0 < p) (hp' : p ≤ 1) (hu : 1 ≤ ω) (hc : 1 ≤ c)
    (hg : goodShape W C K ω p) (ho : o ∈ W) (ht : denseArea T K c) (hn : U.Nonempty)
    (h₀ : lowerScale K c ≤ ω^4) (h₁ : 2*lowerScale K c*overlapCost K 1 ≤ ω^4) :
    coin (pairs n) p (fun G => mark (¬enough W C o U T p K c G)) ≤
      Real.exp (-(ω^4 * U.card)) := by
  by_cases h : C.Nonempty
  · simp only [enough,not_lt]
    exact reservoir_low hp hp' hu hc hg h ho ht U h₀ h₁
  rw [not_nonempty_iff_eq_empty.mp h]
  have he (G : Host n) : enough W ∅ o U T p K c G := by
    have hn' := Nat.zero_lt_of_lt o.isLt
    have hc' : 0 < c := hc
    have ht' : 0 < U.card := card_pos.mpr hn
    have h₃ := places_many ho hg.1 hc ht U (∅ : Host n) hp
    rw [card_empty,pow_zero,one_mul] at h₃
    have h₄ : 0 < U.card * shapeMass W ∅ p :=
      mul_pos (Nat.cast_pos.mpr ht') (shapeMass_pos hn' hp W ∅)
    unfold enough rootedMean lowerScale amount
    simp only [pushGraph,image_empty,empty_subset,mark_true trivial,
      sum_const,nsmul_eq_mul,mul_one]
    field_simp
    linarith
  simp only [he,not_true_eq_false,mark_false (by simp : ¬False),coin_fixed]
  exact (Real.exp_pos _).le

def rarePairs (W : Finset (Fin n)) (C : Host n) (o : Fin n) (p a : ℝ)
    (K L l : ℕ) (G : Host n) : Prop :=
  ∀ v r t, v ∈ fringe W C o L → amount (pushGraph C) (through W o v r t) G <
      atPair W C p a K l

theorem rare_typical (hp : 0 < p) (hp' : p ≤ 1) (hu : 1 ≤ ω)
    (hg : goodShape W C K ω p) (ho : o ∈ W) (hl : (n:ℝ) ≤ (ω^8)^L)
    (ha : 0 < a) (hl' : (n:ℝ)^(1+(1+(1+d))) ≤ a^l) :
    typical n p d (rarePairs W C o p a K L l) := by
  have hn := Nat.zero_lt_of_lt o.isLt
  unfold rarePairs
  refine typical.points hn hp.le hp' fun v => typical.points hn hp.le hp' fun r =>
    typical.points hn hp.le hp' fun t => ?_
  by_cases h : v ∈ fringe W C o L
  · unfold typical
    simp only [h,true_implies,not_lt]
    refine (pair_upper hp hp' hu hg ho (mem_sdiff.mp h).1 hl (mem_sdiff.mp h).2 ha r t l).trans ?_
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) hl'
  exact typical.trivial fun _ h' => (h h').elim

end
end Flagship.Containers.Routing.Universality.Pivot
