import BendDamage

/-!
# Trace losses in terms of unweighted path conditions with vertex prices
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

theorem deficit (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1-x ≤ a) (h' : 1-y ≤ b) : 1-x*y ≤ a+b := by
  rcases le_total x 1 with hl|hl
  · rcases le_total y 1 with hu|hu
    · linarith only [h,h',mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    linarith only [hb,h,mul_le_mul_of_nonneg_left hu hx]
  linarith only [ha,h',mul_le_mul_of_nonneg_right hl hy]

theorem dev_info (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i : V) :
    0 ≤ deviation H W w i ∧ 1-deg H W (clip H W w) i ≤ deviation H W w i := by
  unfold deviation
  refine ⟨add_nonneg (abs_nonneg _) (drop_nn hw H W i),?_⟩
  unfold drop
  linarith only [le_abs_self (1-deg H W w i)]

theorem closed_le (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) (i j : V) :
    1 - closed H W (clip H W w) i j ≤
    deviation H W w i + deviation H W w j + openPaths H W w i j := by
  have ha := clip_pos hw H W
  obtain ⟨hi,hi'⟩ := dev_info hw H W i
  obtain ⟨hj,hj'⟩ := dev_info hw H W j
  linarith only [deficit (degree_nn ha _ _ i) (degree_nn ha _ _ j) hi hj hi' hj',
    path_total H W (clip H W w) i j,paths_mono ha (clip_le hw H W) H W i j]

theorem fourth_loss (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hK : 0 ≤ K) (hd : ∀ i ∈ W, deg H W w i ≤ K) :
    2*Fragments.price (clip H W w) H - edgeSum H W (clip H W w) (closed H W (clip H W w)) ≤
    2*((1+K)*dev H W w) + edgeSum H W w (openPaths H W w) := by
  let a := clip H W w
  let f := deviation H W w
  let g := fun i j => f i + f j + openPaths H W w i j
  have hn (i j) : 0 ≤ g i j := add_nonneg
    (add_nonneg (dev_info hw H W i).1 (dev_info hw H W j).1) (paths_nn hw H W i j)
  have hs : edgeSum H W a (fun i j => 1-closed H W a i j) ≤ edgeSum H W w g :=
    (edges_le (clip_pos hw H W) (B:=g) (fun i _ j _ => closed_le hw H W i j)).trans
      (edges_mono (clip_pos hw H W) (clip_le hw H W) hn (fun _ _ => le_rfl))
  have h₁ : edgeSum H W a (fun i j => 1-closed H W a i j) =
      edgeSum H W a (fun _ _ => 1) - edgeSum H W a (closed H W a) := by
    simp only [edgeSum,mul_sub,sum_sub_distrib]
  have h₂ : edgeSum H W w g =
      edgeSum H W w (fun i j => f i + f j) + edgeSum H W w (openPaths H W w) := by
    simp only [g,edgeSum,mul_add,sum_add_distrib]
  rw [h₁,edge_total hr ho,h₂,edges_both] at hs
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (lost_rows hw hK hd) zero_le_two) le_rfl)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
