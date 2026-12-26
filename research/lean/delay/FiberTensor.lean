import FiberRepeat
import FiberStatic

/-!
# Availability is unchanged by taking disjoint copies
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem newest (hr : ranked H W r) (hp : 0 < p) (hu : p < 1) (hi : i ∈ W) (m : ℕ) :
    avail (page W (m+1)) p (pile W (m+1) H) (band m i) = avail W p H i := by
  have he := page_join (empty_subset (page W m)) (singleton_subset_iff.mpr hi) H p
  have hf := page_join (empty_subset (page W m)) (empty_subset W) H p
  simp only [image_singleton,image_empty,union_empty] at he hf
  have hn := initial_pos hp hu (page_rank hr m).base
  rw [avail,avail,he,hf,mul_div_mul_right _ _ hn.ne']

theorem older (hr : ranked H W r) (hp : 0 < p) (hu : p < 1)
    {z : V × ℕ} (hz : z ∈ page W m) :
    avail (page W (m+1)) p (pile W (m+1) H) z = avail (page W m) p (pile W m H) z := by
  have he := page_join (singleton_subset_iff.mpr hz) (empty_subset W) H p
  have hf := page_join (empty_subset (page W m)) (empty_subset W) H p
  simp only [image_empty,empty_union] at he hf
  rw [avail,avail,he,hf,mul_div_mul_left _ _ (initial_pos hp hu hr.base).ne']

theorem page_moment (hr : ranked H W r) (hp : 0 < p) (hu : p < 1) (m : ℕ) :
    (∑ z ∈ page W m, avail (page W m) p (pile W m H) z ^ 96) =
      m * ∑ i ∈ W, avail W p H i ^ 96 := by
  induction m with
  | zero => simp [page]
  | succ m ih =>
    have he (f : V × ℕ → ℝ) :
        (∑ z ∈ page W (m+1), f z) =
          (∑ i ∈ W, f (band m i)) + ∑ z ∈ page W m, f z := by
      rw [page_succ,sum_union (band_page W m),sum_image (band m).injective.injOn]
    rw [he,Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*_),←ih]
    refine congrArg₂ ((·+·) : ℝ → ℝ → ℝ) ?_ ?_
    · refine sum_congr rfl fun i hi => ?_
      rw [newest hr hp hu hi]
    refine sum_congr rfl fun z hz => ?_
    rw [older hr hp hu hz]

omit [DecidableEq V] in
theorem scaled_spare (W : Finset V) (p q T : ℝ) (m : ℕ) :
    spare (page W m) p q (m*T) = m * spare W p q T := by
  simp only [spare,page,card_product,card_range,Nat.cast_mul]
  ring

end
end Flagship.Containers.Routing.Fibers
