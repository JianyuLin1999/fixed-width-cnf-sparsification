import SplitFiniteEquivalence

/-!
# Four simultaneous bounds on the fifth grid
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

variable {A C : ℝ}

/-- The integer line is available from level one, and the two intermediate
lines from levels two and three. The last line is the desired bound. -/
inductive FifthLine : ℕ → ℝ → ℝ → Prop
  | integer {m : ℕ} (hm : 1 ≤ m) : FifthLine m 0 (2/3)
  | lower {m : ℕ} (hm : 2 ≤ m) : FifthLine m (1/5) (3/4)
  | middle {m : ℕ} (hm : 3 ≤ m) : FifthLine m (2/5) (7/8)
  | upper {m : ℕ} : FifthLine m (4/5) 1

def FifthPrior (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J : Finset I) : Prop :=
  ∀ R, R ⊂ J → ∀ {m s C}, FifthLine m s C → Level W w f T R m s C

theorem FifthPrior.high (prior : FifthPrior W w f T J) : Prior W w f T J (4/5) 1 :=
  fun R hr _ m => prior R hr (.upper (m:=m))

theorem OnGrid.fifth_skip (g : OnGrid w 5) (a : ℕ) (S : Finset V) :
    mass w S ≤ (a:ℝ)/5 ∨ ((a:ℝ)+1)/5 ≤ mass w S := by
  obtain ⟨n,hn⟩ := g.total S
  norm_num at hn
  rcases le_or_gt n a with h|h
  · left
    linarith [show (n:ℝ) ≤ a by exact_mod_cast h]
  right
  linarith [show (a:ℝ)+1 ≤ n by exact_mod_cast (show a+1 ≤ n from h)]

theorem Family.fifth_sum (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : FifthPrior W w f T J) (hu : left W w f T J ≤ m+t)
    (r : ℕ) (x : ℝ) (slot : FifthLine (m-r) s C) (hr : r ≤ m)
    (hx : extra W w f J P ≤ x) (hl : (r:ℝ)+t-s ≤ extra W w f J P)
    (hA : (1+x)*C ≤ (2:ℝ)^r*A) : (J.card:ℝ) ≤ (2:ℝ)^m*A := by
  have ht := h.level_sum p hx hy hu
    (s:=((m-r:ℕ):ℝ)+s) (A:=(2:ℝ)^(m-r)*C)
    (by rw [Nat.cast_sub hr]; linarith)
    (fun R hR => prior R hR.sub slot)
  refine ht.trans ?_
  have he : (2:ℝ)^m = 2^(m-r)*2^r := by rw [←pow_add,Nat.sub_add_cancel hr]
  conv_rhs => rw [he]
  linarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ (2:ℝ)^(m-r) by positivity)]

/-- Any cost at least 2+t can be charged to the integer line two
levels down, or to the binary estimate once the cost reaches three. -/
theorem Family.fifth_far (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : FifthPrior W w f T J) (hu : left W w f T J ≤ m+t)
    (hm : 3 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : 2/3 ≤ A) (hA' : 1+t ≤ 2*A)
    (hx : 2+t ≤ extra W w f J P) : (J.card:ℝ) ≤ (2:ℝ)^m*A := by
  rcases le_total (extra W w f J P) 3 with hx'|hx'
  · exact h.fifth_sum p hy prior hu 2 3 (.integer (by omega)) (by omega)
      hx' (by push_cast; linarith) (by norm_num;linarith)
  refine (h.product p hy).trans ((tangent (by norm_num) hx').trans ?_)
  have he : (2:ℝ)^(left W w f T J - 3) ≤ (2:ℝ)^((m:ℝ)+t-3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2) ((m:ℝ)+t) 3,
    Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast] at he
  norm_num at he
  have hc := (chord ht ht').trans hA'
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (2:ℝ)^m by positivity)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
