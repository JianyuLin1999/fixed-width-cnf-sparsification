import TraceUnpaid
import SplitWidthGraph
import NineIndex

/-!
# A minimum of seventeen labels in a focused obstruction
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem Failure.four_le (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) : 4 ≤ m := by
  by_contra! hm
  have hl : 0 ≤ left W w f T J := a.fam.remaining (card_pos.mp (lt_trans (by positivity) a.size))
  have ht : left W w f T J ≤ 4 := by
    have : (m:ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    linarith only [this,a.cap]
  have hh := a.graph_sub hw hr hc ho
  rw [graph_floor hl ht] at hh
  have hk : ⌊left W w f T J⌋₊ < m+1 :=
    (Nat.floor_lt hl).mpr (by push_cast;exact a.cap)
  exact a.size.not_ge (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Failure.seventeen (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) : 16 < J.card := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (n:=2) (by decide)
    (a.four_le hw hr hc ho)) a.size

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
