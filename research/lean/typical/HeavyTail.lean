import HeavyCenters

/-!
# Charging a high-degree tail to a sample of marked singletons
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


theorem excluded_light (hs : vertexRate S ≤ b) (H : Graph n 2) (X : Point n) :
    Light H (excluded S) 1 b X := by
  intro C _ _
  have he : short 1 C = {∅} := by
    ext Y
    rw [mem_short,mem_singleton]
    exact ⟨fun h => card_eq_zero.mp (by omega),fun h => by simp [h]⟩
  simpa [cost,he,freq,row_excluded,vacant_next,vertexRate] using hs

theorem excluded_tail (ha : Uniform A j) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hs : vertexRate S ≤ b) (hd : 0 ≤ d) (hm : Mixed H A 1 t d)
    (hj : t ≤ j) (ht : l ≤ t) (hl : b^l ≤ d) :
    avg A (fun X => flag (l < (X ∩ S).card)) ≤ 4*bill j t*d := by
  have hr : Ranked 1 (excluded S) := by
    intro E he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    simp
  have h₀ : avg A (fun X => flag (¬Light H (excluded S) 1 b X)) ≤ d := by
    exact avg_le hd fun X _ => by rw [flag_no (not_not.mpr (excluded_light hs H X))]; exact hd
  refine le_trans (avg_mono ?_) (witness_rare hr ha hb hb' hd hm hj (by simpa using ht) hl h₀)
  intro X _
  by_cases h : l < (X ∩ S).card
  · obtain ⟨P,hp,hP⟩ := exists_subset_card_eq h.le
    have hw : witness (excluded S) 1 l X := by
      refine ⟨∅,empty_subset _,hr.empty,P,hp.trans inter_subset_left,hP,by simp,?_⟩
      intro v hv h
      exact h {v} (mem_image_of_mem _ (mem_inter.mp (hp hv)).2) Subset.rfl
    rw [flag_yes (Or.inr hw),flag_yes h]
  rw [flag_no h]
  exact flag_nn _

theorem light_tail (hn : 0 < n) (hj₀ : 0 < j) (hg : Uniform G 2) (hc : cleared j G)
    (hs : vertexRate S ≤ a/2) (ha : 0 < a) (hl : 16*(l:ℝ) ≤ a*j)
    (hA : Uniform A j) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (he : 4*(edgeRate G*j) ≤ b*a) (hd : 0 ≤ d) (hm : Mixed H A 1 t d)
    (hj : t ≤ j) (ht : l ≤ t) (hp : b^l ≤ d) :
    avg A (fun X => flag (¬Light H (strike S G) 2 a X)) ≤ 4*bill j t*d := by
  have hw := le_of_mul_le_mul_right ((heavy_size hg hn j a).trans he) ha
  refine le_trans (avg_mono ?_) (excluded_tail hA hb hb' hw hd hm hj ht hp)
  intro X hX
  by_cases hx : (X ∩ heavyVertices G j a).card ≤ l
  · rw [flag_no (not_not.mpr (light_of_few hn hj₀ hg hc hs ha.le hl (hA X hX) hx))]
    exact flag_nn _
  rw [flag_yes (not_le.mp hx)]
  exact flag_le _

end
end Typical.Survival
