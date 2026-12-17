import BarrierUnion

/-!
# The optimized ratio is multiplicative
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem compatible (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hx : X ⊆ W) (hs : S ⊆ D) (ha : Allows H W X A) (hb : Allows G D S B) :
    Allows (H ∪ G) (W ∪ D) (X ∪ S) (A ∪ B) := by
  intro Y _ hy E he
  rcases mem_union.mp he with he|he
  · rw [union_right_comm]
    exact drop_right hd hh hs (applied ha hh
      (fun _ hf => hy _ (mem_union_left _ hf))) E he
  · rw [union_comm X S,union_right_comm]
    exact drop_right hd.symm hg hx (applied hb hg
      (fun _ hf => hy _ (mem_union_right _ hf))) E he

theorem product_score (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hx : X ⊆ W) (hs : S ⊆ D) (ht : 0 ≤ t) (hp : 0 ≤ p) :
    score (H ∪ G) (W ∪ D) t p (X ∪ S) = score H W t p X * score G D t p S := by
  apply le_antisymm (upper_product hd ht (by positivity) H G X S)
  obtain ⟨A,hA,ha,ha'⟩ := choose_stored H W X t (p/4)
  obtain ⟨B,hB,hb,hb'⟩ := choose_stored G D S t (p/4)
  apply le_trans _ (lower (compatible hd hh hg hx hs ha hb) t (p/4))
  rw [←ha',←hb',ratio,ratio,ratio,factor_Z hd hA hB,factor_Z hd hA hB,div_mul_div_comm]

end
end Flagship.Containers.Routing.RatioBound.Barrier
