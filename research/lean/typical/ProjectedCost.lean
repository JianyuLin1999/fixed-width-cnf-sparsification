import CodingCost
import ProjectedDictionary
import ExactDictionary

/-!
# Projected clause counts on uniform positive inputs

Each probability counts original assignments. The single-piece exact
lower bound is unconditional. For the many-piece, approximate result
the two probabilistic inputs are displayed as explicit hypotheses.
-/
open Filter
open scoped Topology
namespace Typical.ProjectedDictionary
variable {w k : ℕ} {ε d α δ : ℝ} {p M : ℕ → ℕ}

/-- Normalization by (w-1) log₂ V per clause. -/
def Small (k w : ℕ) (p : ℕ → ℕ) (rate : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (p n:ℝ) * ((w-1:ℕ):ℝ) * Real.log (n.choose k) ≤
    rate * n.choose k * Real.log 2

theorem budget (hk : 2 ≤ k) (hw : 2 ≤ w) (he : 0 < ε)
    (hb : Small k w p (d-2*ε)) :
    ∀ᶠ n : ℕ in atTop, ((dict n w (p n)).card : ℝ) ≤
      (2:ℝ)^((d-ε) * n.choose k) := by
  filter_upwards [Coding.eventual_cost hk hw he p hb] with n h
  exact (Nat.cast_le.mpr (dict_card n w (p n))).trans h

/-- The success probability tends to zero below the leading clause count,
even for unrestricted existential auxiliary variables. -/
theorem exact_one (hk : 2 ≤ k) (hw : 2 ≤ w) (he : 0 < ε)
    (hb : Small k w p (1-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (dict n w (p n)) 1 0))
      atTop (𝓝 0) := by
  apply ExactDictionary.one_tendsto_zero hk (show 0 < ε/2 by positivity)
  exact budget hk hw (by positivity) (by rw [show 1-2*(ε/2) = 1-ε by ring]; exact hb)

/-- The conditional version has no additional assumptions on how
projection or description length is implemented. -/
theorem approximate (hk : 2 ≤ k) (hw : 2 ≤ w) (hd : 0 ≤ δ) (he : 0 < ε)
    (s : ∀ n, Parameters n k)
    (valid : ∀ᶠ n : ℕ in atTop, (s n).Valid (M n) δ (Real.exp (-(k : ℝ)*α)) ε)
    (regular : Tendsto (fun n => prob (s n).atypical) atTop (𝓝 0))
    (hb : Small k w p (Real.exp (-(k:ℝ)*α)-2*ε)) :
    Tendsto (fun n => prob (successes (edges n k) (dict n w (p n)) (M n) δ))
      atTop (𝓝 0) :=
  typical_lower hk hd he s valid regular _ (budget hk hw he hb)
end Typical.ProjectedDictionary
