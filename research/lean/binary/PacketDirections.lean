import PacketNeighborhood
import PacketCurve

/-!
# The concrete two groups of moment directions
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {C M N R : ℕ} {δ x α ε : ℝ}
open Binary Rate

def directions (p C : ℕ) : Finset (ZMod p) := (range C).image Nat.cast

variable [Fact p.Prime]

theorem casts_below {x y : ℕ} (hx : x < p) (hy : y < p) (he : (x:ZMod p) = (y:ZMod p)) :
    x = y := by
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he

theorem directions_size (hc : C ≤ p) : (directions p C).card = C := by
  refine (card_image_of_injOn ?_).trans (card_range C)
  intro x hx y hy
  exact casts_below ((mem_range.mp hx).trans_le hc) ((mem_range.mp hy).trans_le hc)

theorem concrete_mix (hk : 0 < K) (hc : 2*J ≤ p) (hh : p^(K+1) ≤ 2^(K+1)*h)
    (hJ : 2*b*K*(2^(K+1)*(2*t)) < J) (hb : p^(K+1) ≤ b*u^(K+1))
    (hp : 2*b*J*(2*J) ≤ p) : Mix (directions p (2*J)) K h t u := by
  let I := directions p J
  let I' := (Ico J (2*J)).image (Nat.cast : ℕ → ZMod p)
  refine ⟨hk,hh,I,I',J,b,?_,?_,?_,directions_size (by omega),?_,hJ,hb,?_⟩
  · exact image_mono _ (range_mono (by omega))
  · exact image_mono _ (fun _ hx => mem_range.mpr (mem_Ico.mp hx).2)
  · refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx'
    have hi' := mem_range.mp hi
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    have := casts_below (by omega : j < p) (by omega : i < p) he
    omega
  · refine (card_image_of_injOn ?_).trans (by rw [Nat.card_Ico]; omega)
    intro i hi j hj
    exact casts_below ((mem_Ico.mp hi).2.trans_le hc) ((mem_Ico.mp hj).2.trans_le hc)
  rwa [directions_size hc]


end
end Flagship.Folded
