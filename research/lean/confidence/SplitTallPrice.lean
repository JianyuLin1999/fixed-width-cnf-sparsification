import SplitTallLog
import SplitWidthMinimal

/-!
# The price loss on a large omission row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {t s x y p q z d T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

theorem Failure.tall_row (a : Failure W w f T J m)
    (hp : RowAt f J P) (hP : 5*(J.card:ℝ) < 12*P.card)
    (hq : 1+q ≤ extra W w f J P) :
    2*left W w f T J - mass w (living W f J) - 1 ≤
      11*(1-q) + (1-mass w (bloc W f J P)) + 24*(1-2*((P.card:ℝ)/J.card)) := by
  have hc : (2:ℝ)^m ≤ J.card := a.many.le
  have hs : (P.card:ℝ) ≤ (2:ℝ)^spreadPrice W w f T P := a.fam.spread P
  have ht := tall_exponent (show 0 < (P.card:ℝ) by exact_mod_cast card_pos.mpr hp.ne)
    hc hP (a.row_half hp) hs
  have hd := a.fam.spread_drop hp
  unfold spreadPrice at hd ht
  linarith only [ht,hd,a.cap,hq]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
