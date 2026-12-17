import ExpectedRestoration

/-!
# A birthday upper bound with a hard deletion budget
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


theorem Precise.color_attack (hp : Precise 2 j Z H) (hz : 256 ≤ Z) (hz' : Z ≤ (n:ℝ))
    (hn : 0 < n) (hj : 2 ≤ j) (hk : 0 < k)
    (hm : (n:ℝ)^2/4/k ≤ m+1) :
    ∃ G ⊆ layer 2 H, G.card ≤ m ∧ ((avoids (layer j H) G).card:ℝ) ≤
      (envelope 1 (1/(k:ℝ)) j + 16*(j:ℝ)^2/Z)*(layer j H).card := by
  let L := 4*((j:ℝ)/n)^2 * (layer j H).card
  let p := fun f : Coloring n k => ((avoids (layer j H) (frozen H f)).card:ℝ) +
    L*allowance n Z (drift H f)
  have hz₀ : 0 < Z := by linarith
  have hl : 0 ≤ L := by unfold L; positivity
  have he : avg univ p ≤
      (envelope 1 (1/(k:ℝ)) j + 16*(j:ℝ)^2/Z)*(layer j H).card := by
    unfold p
    rw [avg_add,avg_mul]
    refine (add_le_add (color_mean hk H j) (mul_le_mul_of_nonneg_left
      (allowance_mean hp hz hz' hn hj hk) hl)).trans_eq ?_
    unfold L
    field_simp
    ring
  obtain ⟨f,_,hf⟩ := avg_le_some (palette hk) he
  obtain ⟨G,hG,hc,hb⟩ := fix_quota _ m
    (by unfold allowance;positivity) (hp.allow hz hn hj hk hm f)
  refine ⟨G,hG.trans (filter_subset _ _),hc,?_⟩
  apply (hp.restore_bound hz hn (frozen_rank H f) G).trans
  rw [mul_comm _ (4*((j:ℝ)/n)^2 * (layer j H).card)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hl)).trans hf

theorem Precise.relax (hp : Precise h j Z H) (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ Z) :
    Precise h j a H := by
  have hz : 0 < Z := ha.trans_le ha'
  have hu : (Z^3)⁻¹ ≤ (a^3)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  refine ⟨fun i hi => ?_,fun i hi X hx => ?_⟩
  · apply (hp.1 i hi).trans
    have := ideal_pos hn 2 0 i
    have := ideal_pos hn 2 i (j-i)
    gcongr
  apply (hp.2 i hi X hx).trans
  have := ideal_pos hn 2 i (j-i)
  gcongr

end
end Typical.Survival
