import DyadThin

/-!
# Counting by the free endpoint, and the loss from low-degree sites
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

def low (H : Graph V) (W : Finset V) (w : V → ℝ) (z : ℝ) (v : V) :=
  if deg H W w v < 1-z then (1 : ℝ) else 0

theorem low_gap (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hg : Hits G H)
    (hS : singles S ⊆ G) (z : ℝ) :
    z * ∑ v ∈ S, w v * low H W w z v ≤ Fragments.price w G - T := by
  let B := S.filter fun v => deg H W w v < 1-z
  have hb : B ⊆ S := filter_subset _ _
  have he : ∑ v ∈ S, w v * low H W w z v = ∑ v ∈ B, w v := by
    unfold B;rw [sum_filter];simp [low,mul_ite]
  have hu : ∑ v ∈ B, w v * ∑ y ∈ adj H W v \ (S \ B), w y ≤
      (1-z) * ∑ v ∈ B, w v := by
    rw [mul_comm,Finset.sum_mul]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v).le
    exact le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun y _ _ => (hw y).le) (mem_filter.mp hv).2.le
  rw [he]
  linarith [replace_sites hr ho hw hc hg hS hb]

theorem turn (H : Graph V) (W S : Finset V) (w : V → ℝ) (v : V) :
    w v * ∑ y ∈ adj H W v \ S, w y =
      ∑ y ∈ W \ S, if ({v,y} : Finset V) ∈ H then w v * w y else 0 := by
  rw [show adj H W v \ S = (W \ S).filter (fun y => ({v,y} : Finset V) ∈ H) by
    ext y; simp [adj]; tauto, sum_filter,Finset.mul_sum]
  simp [mul_ite]

theorem reverse_edges (hw : ∀ v, 0 < w v) (hs : S ⊆ W) :
    ∑ v ∈ S, w v * ∑ y ∈ adj H W v \ S, w y ≤
    ∑ y ∈ W \ S, w y * deg H W w y := by
  simp_rw [turn]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have he : ∑ v ∈ S, (if ({v,y} : Finset V) ∈ H then w v * w y else 0) =
      w y * ∑ v ∈ adj H S y, w v := by
    rw [adj,sum_filter,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [pair_comm v y,mul_ite,mul_zero,mul_comm (w y)]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      fun v _ _ => (hw v).le) (hw y).le

theorem two_charges (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hg : Hits G H)
    (hS : singles S ⊆ G) (hs : S ⊆ W) (hp : 0 < p) (hp' : p ≤ 1)
    (hL : ∀ v ∈ W, deg H W w v ≤ L) :
    p * ∑ v ∈ S, w v ≤ Fragments.price w G - T +
    p * (∑ y ∈ W \ S, w y * deg H W w y) + p^2 * (L * ∑ v ∈ S, w v) := by
  have hh : ∑ v ∈ S, w v * deg H W w v ≤ L * ∑ v ∈ S, w v := by
    rw [mul_comm,Finset.sum_mul]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hL v (hs hv)) (hw v).le
  exact (thin hr ho hw hc hg hS hs hp hp').trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (reverse_edges hw hs) hp.le))
    (mul_le_mul_of_nonneg_left hh (sq_nonneg p)))

end
end Flagship.Containers.Routing.Precision.Dyad
