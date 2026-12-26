import SplitGridUnit

/-!
# The integer bound away from a unit difference
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

/-- Only the gaps in the possible subset sums near one and two matter. -/
structure GridGap (w : V → ℝ) (s : ℝ) : Prop where
  lower : 0 ≤ s
  upper : s < 1
  jump : ∀ S : Finset V, 1 < mass w S → 2-s ≤ mass w S
  cases : ∀ S : Finset V, 1 ≤ mass w S →
    mass w S ≤ 4/3 ∨ (1+s ≤ mass w S ∧ mass w S ≤ 5/3) ∨ 2 ≤ mass w S

def Separated (w : V → ℝ) (f : I → Finset V) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 1 < mass w (f i \ f j)

theorem Separated.sub (h : Separated w f J) (hp : P ⊆ J) : Separated w f P :=
  fun i hi j hj => h i (hp hi) j (hp hj)

def IntegerPrior (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J : Finset I) : Prop :=
  ∀ R, R ⊂ J → ∀ m : ℕ, left W w f T R ≤ m+1 →
    (R.card:ℝ) ≤ (2:ℝ)^m * (3/2)

theorem Family.cut_base (h : Family W w f T) (hs : Separated w f J)
    (hu : left W w f T J ≤ 1) : J.card ≤ 1 := by
  by_contra! hh
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hh
  exact (hs i hi j hj hn).not_ge ((h.directed_left hi hj).trans hu)

theorem Family.cut_far (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (hx : 2 ≤ extra W w f J P)
    (hu : left W w f T J ≤ m+1) : (J.card:ℝ) ≤ (2:ℝ)^m * (3/2) := by
  refine (h.product p hy).trans ((tangent (by norm_num) hx).trans ?_)
  have he : (2:ℝ)^(left W w f T J - 2) ≤ (2:ℝ)^((m:ℝ)-1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2) (m:ℝ) 1, Real.rpow_natCast, Real.rpow_one] at he
  linarith

/-- At an integer level a separated family uses at most three quarters
of the binary bound. -/
theorem Family.grid_cut (h : Family W w f T) (g : GridGap w s)
    (hs : Separated w f J) (prior : Prior W w f T J s 1)
    (tight : IntegerPrior W w f T J)
    (hu : left W w f T J ≤ m+1) : (J.card:ℝ) ≤ (2:ℝ)^m * (3/2) := by
  by_cases hc : 1 < J.card
  case neg =>
    have he : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
    exact he.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num))
  cases m with
  | zero =>
    norm_num at hu
    exact False.elim (hc.not_ge (h.cut_base hs hu))
  | succ m =>
    push_cast at hu
    rw [pow_succ]
    obtain ⟨P,Q,p,hy⟩ := h.oriented hc
    rcases (h.gain p.first).eq_or_lt with hx|hx
    · have ha := tight _ p.first.sub m (by linarith [h.price_drop p.first])
      have hb := tight _ p.second.sub m (by linarith [h.price_drop p.second])
      have hn := h.sides p
      rw [←hx,one_mul] at hn
      linarith
    rcases le_total 2 (extra W w f J P) with hz|hz
    · simpa only [pow_succ] using h.cut_far p hy hz (m:=m+1) (by push_cast; exact hu)
    have he : 2-s ≤ extra W w f J P := g.jump _ hx
    have ha := prior _ p.first.sub p.first.ne m
      (by linarith [left_drop (w:=w) (T:=T) (W:=W) p.first he])
    have hb := prior _ p.second.sub p.second.ne m
      (by linarith [left_drop (w:=w) (T:=T) (W:=W) p.second (he.trans hy)])
    linarith [h.sides p,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg Q.card)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
