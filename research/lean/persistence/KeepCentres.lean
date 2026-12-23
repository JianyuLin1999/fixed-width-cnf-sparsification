import KeepAddUp
import KeepFullStar

/-!
# Choosing the centre when the weights are prescribed
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def boundAt (W : Finset V) (q : V → ℝ) (a : ℝ) :=
  ∀ u ∈ W, leafFactor q (W.erase u) ≤ a

theorem off_size (hn : 3 ≤ W.card) (hu : u ∈ W) : 2 ≤ (W.erase u).card := by
  rw [card_erase_of_mem hu]
  omega

theorem at_centre (H : Graph V) (hn : 3 ≤ W.card) (hq : ∀ v, 0 < q v) (ha : boundAt W q a) :
    eachPivot H W (fun Y u => sumAt H W Y q u ≤ a * pivotMass H W Y q u) := by
  intro Y hs hy u hu
  rw [all_options hy hu,pair_options hy hu]
  exact (given_weights (closed_options ..) hq (off_size hn (hs hu))).trans
    (mul_le_mul_of_nonneg_right (ha _ (hs hu)) (mass_nn (fun v => (hq v).le) ..))

theorem centres (H : Graph V) (hn : 3 ≤ W.card) (hz : ∀ v, 0 ≤ z v)
    (hq : ∀ v, 0 < q v) (hw : ∀ v, 0 ≤ w v) (ha : boundAt W q a) :
    fanSum H W z q w ≤ a * layer H W z q w 2 := by
  rw [by_pivot,layer_by_pivot,←sum_scale]
  exact add_up hz hw (at_centre H hn hq ha)

theorem chosen (hb : Based H W) (hn : 3 ≤ W.card) (hz : ∀ v, 0 < z v)
    (hq : ∀ v, 0 < q v) (hw : ∀ v, 0 < w v) (ha : boundAt W q a)
    (hc : 0 < layer H W z q w 2) (he : fanSum H W z q w = a * layer H W z q w 2) :
    ∃ u ∈ W, trim H = spokes u (W.erase u) ∧ leafFactor q (W.erase u) = a := by
  have h : layer H W z q w 2 = sumOn H W z w (fun Y u => pivotMass H W Y q u) :=
    layer_by_pivot ..
  rw [by_pivot,h,←sum_scale] at he
  rw [h] at hc
  obtain ⟨Y,hs,hy,u,hu,hp⟩ := some_pivot (fun v => (hz v).le) (fun v => (hw v).le) hc
  have hh : sumAt H W Y q u = a * pivotMass H W Y q u :=
    add_up_eq hz hw (at_centre H hn hq ha) he Y hs hy u hu
  rw [pair_options hy hu] at hp
  rw [all_options hy hu,pair_options hy hu] at hh
  have hle := given_weights (closed_options H W Y u) hq (off_size hn (hs hu))
  have h₀ := ha u (hs hu)
  refine ⟨u,hs hu,full_options hb hy hs hu ?_,le_antisymm h₀
    (le_of_mul_le_mul_right (hh.ge.trans hle) hp)⟩
  by_contra hn'
  exact hh.not_lt ((proper_weights (closed_options ..) hq (off_size hn (hs hu)) hp hn').trans_le
    (mul_le_mul_of_nonneg_right h₀ hp.le))

end
end Flagship.Containers.Routing.Persistence
