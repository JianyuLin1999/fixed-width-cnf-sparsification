import SplitFiveDistance
import SplitFiniteEquivalence

/-!
# Initial bounds for separated families on the one-fifth grid
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem OnGrid.fifth_separator (g : OnGrid w 5) (hs : Separated w f J)
    (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    6/5 ≤ mass w (f i \ f j) := by
  obtain ⟨n,hn⟩ := g.total (f i \ f j)
  norm_num at hn
  have hx : 5 < n := by exact_mod_cast (show (5:ℝ) < n by linarith [hs _ hi _ hj hne])
  have : (6:ℝ) ≤ n := by exact_mod_cast hx
  linarith

theorem Family.fifth_two (h : Family W w f T) (_g : OnGrid w 5)
    (hs : Separated w f J) (_hf : ∀ i ∈ J, f i ⊆ W)
    (hu : left W w f T J ≤ 2) : J.card ≤ 2 :=
  h.two_at_two hs hu

theorem Family.fifth_three (h : Family W w f T) (g : OnGrid w 5)
    (hs : Separated w f J) (_hf : ∀ i ∈ J, f i ⊆ W)
    (hu : left W w f T J ≤ 2+1/5) : J.card ≤ 3 := by
  apply h.three_below_twice (x:=6/5) (by linarith) (by linarith)
  exact fun _ hi _ hj hne => g.fifth_separator hs hi hj hne

theorem Family.fifth_four (h : Family W w f T) (_g : OnGrid w 5)
    (_hs : Separated w f J) (_hf : ∀ i ∈ J, f i ⊆ W)
    (hu : left W w f T J ≤ 2+4/5) : J.card ≤ 4 :=
  h.four_below_three (by linarith)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
