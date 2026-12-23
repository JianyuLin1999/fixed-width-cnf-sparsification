import RoundColor
import RoundFactor

/-!
# Effect on a single set of merging a pair of colors
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def score (k n : ℕ) (T : Finset V) (f : V → V) : ℝ :=
  if Pure T f then level k n (T.image f).card else 0

def change (k n : ℕ) (T : Finset V) (f : V → V) (S : Finset V) :=
  ∑ u ∈ S, ∑ v ∈ S, (score k n T (join f u v) - score k n T f)

theorem score_nn (k n : ℕ) (T : Finset V) (f : V → V) : 0 ≤ score k n T f := by
  unfold score
  split
  · exact level_nn ..
  · exact le_rfl

theorem stay (hu : u ∉ T) (hv : v ∉ T) (f : V → V) (k n : ℕ) :
    score k n T f ≤ score k n T (join f u v) := by
  by_cases h : Pure T f
  · obtain ⟨hp,hq⟩ := outside h hu hv
    simp [score,h,hp,hq]
  exact (show score k n T f = 0 from if_neg h).le.trans (score_nn ..)

theorem merge_reward (hp : Pure T f) (k n : ℕ) (S : Finset V) :
    (if splitAt T f S then level k n ((T.image f).card-1) else 0) ≤
    ∑ u ∈ S, ∑ v ∈ S, score k n T (join f u v) := by
  have nn (u v : V) := score_nn k n T (join f u v)
  have hn (u : V) (_ : u ∈ S) :
      0 ≤ ∑ v ∈ S, score k n T (join f u v) := sum_nonneg fun v _ => nn u v
  split
  · rename_i h
    obtain ⟨u,hu,v,hv,hd⟩ := h
    obtain ⟨hs,ht⟩ := mem_inter.mp hu
    obtain ⟨hs',ht'⟩ := mem_inter.mp hv
    refine le_trans ?_ (single_le_sum hn hs)
    refine le_trans ?_ (single_le_sum (f:=fun v => score k n T (join f u v))
      (fun _ _ => nn _ _) hs')
    rw [score,if_pos (inside hp ht ht'),←shorter ht ht' hd,Nat.add_sub_cancel]
  exact sum_nonneg hn

theorem add_back (k n : ℕ) (S T : Finset V) (f : V → V) :
    change k n T f S + (S.card:ℝ)^2 * score k n T f =
    ∑ u ∈ S, ∑ v ∈ S, score k n T (join f u v) := by
  simp only [change,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

end
end Flagship.Containers.Routing.Rounding
