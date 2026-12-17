import TwoTolls

/-!
# Restoring the missing-vertex term in the ratio recurrence
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


def optionValue (F : Finset (Point n)) (S X : Point n) (v : Fin n) :=
  (1-flag (v ∈ S))*val F X

def options (A F : Finset (Point n)) (S : Point n) (i : ℕ) :=
  tip A i (optionValue F S)

theorem strike_rank (hg : Uniform G 2) (S : Point n) : Ranked 2 (strike S G) := by
  apply Ranked.union
  · intro E he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    simp
  intro E he
  rw [hg _ he]
  omega

theorem strike_zero (G : Finset (Point n)) (X : Point n) {v : Fin n} (hv : v ∈ S) :
    val (strike S G) (insert v X) = 0 :=
  flag_no fun h => h {v} (mem_union_left _ (mem_image_of_mem _ hv))
    (singleton_subset_iff.mpr (mem_insert_self _ _))

theorem option_estimate (ha : Uniform A j) (hi : i < j)
    (hp : |tip A i (fun X v => val F X * bias H (excluded S) 2 X v)| ≤ d) :
    |(1-vertexRate S)*law A i (val F) - options A F S i| ≤ d := by
  rw [options,←tip_before ha hi,←tip_mul,←tip_sub]
  refine le_trans (le_of_eq (congrArg abs (tip_congr ha hi ?_))) hp
  intro X _ v _
  rw [vertex_mark,optionValue]
  ring

theorem masked_step (ha : Uniform A j) (hi : i+1 < j)
    (hg : Uniform G 2) (S : Point n) :
    ((i:ℝ)+1)*twin A i (val (strike S G)) ≤
      options A (strike S G) S (i+1)+i*law A (i+2) (val (strike S G)) := by
  rw [twin,options,←tip_mul,←tip_next ha hi,←tip_mul,←tip_add]
  apply tip_mono ha hi
  intro X hx v _
  by_cases hv : v ∈ S
  · have h₁ : (avg X fun u => val (strike S G) (insert v (X.erase u))) = 0 := by
      simp [strike_zero _ _ hv,avg]
    rw [h₁,mul_zero,mul_zero,optionValue,flag_yes hv,sub_self,zero_mul,strike_zero _ _ hv,
      mul_zero,add_zero]
  rw [optionValue,flag_no hv,sub_zero,one_mul]
  simpa only [Nat.cast_one,one_mul,add_sub_cancel_right] using
    pointwise_moon (h:=1) (strike_rank hg S) (by omega) hx v

theorem option_drop (hg : Uniform G 2) (S X : Point n) (v : Fin n) :
    optionValue (strike S G) S X v ≤ val (strike S G) (insert v X) +
      val (strike S G) X * hits G 2 X v := by
  have hn : 0 ≤ val (strike S G) (insert v X) := flag_nn _
  have hp : 0 ≤ val (strike S G) X := flag_nn _
  have hh := hits_nn G 2 X v
  rw [optionValue]
  by_cases hv : v ∈ S
  · rw [flag_yes hv,sub_self,zero_mul]
    positivity
  rw [flag_no hv,sub_zero,one_mul]
  by_cases hX : Free (strike S G) X
  · rw [show val (strike S G) X = 1 from flag_yes hX,one_mul]
    by_cases h₁ : Free G (insert v X)
    · have hf : Free (strike S G) (insert v X) := by
        intro E he
        rcases mem_union.mp he with h|h
        · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
          intro h'
          have he' := (mem_insert.mp (singleton_subset_iff.mp h')).resolve_left (by
            rintro rfl; exact hv hw)
          exact hX {w} (mem_union_left _ (mem_image_of_mem _ hw)) (singleton_subset_iff.mpr he')
        exact h₁ E h
      rw [show val (strike S G) (insert v X) = 1 from flag_yes hf]
      linarith
    have hr : Ranked 2 G := fun E he => by rw [hg E he];omega
    exact (hit_of_blocked hr (fun E he => hX E (mem_union_right _ he)) h₁).trans
      (le_add_of_nonneg_left hn)
  rw [show val (strike S G) X = 0 from flag_no hX,zero_mul,add_zero]
  exact hn

end
end Typical.Survival
