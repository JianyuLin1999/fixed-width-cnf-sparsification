import BarrierCopy

/-!
# The lower bound compounds for independent blocks
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

structure Witness (H : Graph V) (W : Finset V) (k s n : ℕ) (a t p q R x : ℝ) : Prop where
  small : n ≤ W.card
  upper : W.card ≤ 2*n
  rank : ranked H W k
  heavy : Heavy q (7/8*(q*W.card)) H
  easy : coin W p (okay H) ≤ Real.exp (-(W.card*p)/4)
  pos : 0 < norm H W a t p
  rare : light H W a t p q s R ≤ Real.exp (-x)*norm H W a t p

theorem Witness.merge (hd : Disjoint W D) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q)
    (A : Witness H W k s n a t p q R x) (B : Witness G D k s m a t p q R y) :
    Witness (H ∪ G) (W ∪ D) k s (n+m) a t p q R (x+y) := by
  have hh : Stored H W := fun _ h => (A.rank _ h).2.1
  have hg : Stored G D := fun _ h => (B.rank _ h).2.1
  have h₁ := card_union_of_disjoint hd
  have h₂ := norm_eq hd hh hg ht hp a
  refine ⟨by rw [h₁];exact Nat.add_le_add A.small B.small,
    by rw [h₁,mul_add];exact Nat.add_le_add A.upper B.upper,?_,?_,?_,?_,?_⟩
  · intro E he
    rcases mem_union.mp he with he|he
    · exact ⟨(A.rank _ he).1,(hh _ he).trans subset_union_left,(A.rank _ he).2.2⟩
    · exact ⟨(B.rank _ he).1,(hg _ he).trans subset_union_right,(B.rank _ he).2.2⟩
  · rw [h₁,Nat.cast_add,mul_add,mul_add]
    exact add_heavy hd hh hg hq A.heavy B.heavy
  · rw [coin_product hd hh hg,h₁,Nat.cast_add,add_mul,neg_add,add_div,Real.exp_add]
    have h₃ : 0 ≤ coin D p (okay G) := by
      rw [←flat D p 0]
      exact compare hp hu (by intro X _;unfold okay;split <;> norm_num)
    exact mul_le_mul A.easy B.easy h₃ (Real.exp_pos _).le
  · rw [h₂];exact mul_pos A.pos B.pos
  · rw [h₂,neg_add,Real.exp_add,mul_mul_mul_comm]
    have h₃ : 0 ≤ light G D a t p q s R := by
      rw [←law_const D a 0]
      exact law_mono ha (fun X _ => quiet_nn ht hp ..)
    exact (light_le hd hh hg ht hp ha hq s R).trans
      (mul_le_mul A.rare B.rare h₃ (mul_nonneg (Real.exp_pos _).le A.pos.le))

end
end Flagship.Containers.Routing.RatioBound.Barrier
