import SwapColor

/-!
# The exact birthday product from uniform random colors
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
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


theorem palette (hk : 0 < k) : (univ : Finset (Coloring n k)).Nonempty :=
  ⟨fun _ => ⟨0,hk⟩,mem_univ _⟩

theorem palette_step (hk : 0 < k) (hv : v ∉ X) (f : Coloring n k) :
    (avg univ fun x => flag (rainbow (update f v x) (insert v X))) =
      line 1 (1/(k:ℝ)) X.card * flag (rainbow f X) := by
  simp only [rainbow_more hv]
  by_cases hc : rainbow f X
  · simp only [hc,true_and,flag_yes True.intro,mul_one]
    have he : @Finset.filter (Fin k) (fun x => x ∉ X.image f)
        (fun _ => Classical.propDecidable _) univ = univ \ X.image f := by
      ext x
      simp
    have hp := card_image_of_injOn (show Set.InjOn f (X : Set (Fin n)) from hc)
    have hs : X.card ≤ k := by
      rw [← hp]
      exact (card_le_univ _).trans_eq (Fintype.card_fin k)
    rw [avg,flag_sum,he,card_sdiff_of_subset (subset_univ _),hp,card_univ,Fintype.card_fin,
      Nat.cast_sub hs,line]
    field_simp
  simp [hc,flag,avg]

theorem birthday (hk : 0 < k) (X : Point n) :
    (avg univ fun f : Coloring n k => flag (rainbow f X)) =
      envelope 1 (1/(k:ℝ)) X.card := by
  induction X using Finset.induction_on with
  | empty =>
    have hs (f : Coloring n k) : rainbow f ∅ := by simp [rainbow]
    simp only [hs,flag_yes True.intro,avg_const (palette hk),envelope,card_empty,range_zero,prod_empty]
  | @insert v X hv ih =>
    rw [resample_avg hk v _ _ (palette_step hk hv),avg_mul,ih,
      card_insert_of_notMem hv,envelope,envelope,prod_range_succ,mul_comm]

def frozen (H : Graph n 2) (f : Coloring n k) :=
  (layer 2 H).filter fun E => ¬rainbow f E

theorem frozen_rank (H : Graph n 2) (f : Coloring n k) : Uniform (frozen H f) 2 :=
  fun _ he => uniform_layer H _ _ (mem_filter.mp he).1

theorem frozen_free (hx : X ∈ layer j H) (f : Coloring n k) :
    Free (frozen H f) X → rainbow f X := by
  intro h u hu v hv he
  by_contra hne
  have hs : ({u,v} : Point n) ⊆ X := insert_subset hu (singleton_subset_iff.mpr hv)
  have hc : ({u,v} : Point n) ∈ layer 2 H :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono hs).trans
      (mem_filter.mp (mem_filter.mp hx).1).2⟩,card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
  exact h _ (mem_filter.mpr ⟨hc,fun hi => hne (hi (mem_insert_self u {v})
    (mem_insert_of_mem (mem_singleton_self v)) he)⟩) hs

end
end Typical.Survival
