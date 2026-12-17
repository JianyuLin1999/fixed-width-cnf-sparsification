import CollisionBias

/-!
# First moment of surviving cliques and variance of the deletion count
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


def drift (H : Graph n 2) (f : Coloring n k) :=
  ((frozen H f).card:ℝ) - (layer 2 H).card/(k:ℝ)

theorem color_mean (hk : 0 < k) (H : Graph n 2) (j : ℕ) :
    (avg univ fun f : Coloring n k => ((avoids (layer j H) (frozen H f)).card:ℝ)) ≤
      envelope 1 (1/(k:ℝ)) j * (layer j H).card := by
  have hs (f : Coloring n k) :
      ((avoids (layer j H) (frozen H f)).card:ℝ) ≤ ∑ X ∈ layer j H, flag (rainbow f X) := by
    rw [flag_sum]
    apply Nat.cast_le.mpr
    exact card_le_card fun X hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1,frozen_free (mem_filter.mp hx).1 _ (mem_filter.mp hx).2⟩
  apply (avg_mono (fun f _ => hs f)).trans
  rw [avg_sum]
  simp only [birthday hk]
  rw [sum_congr rfl (g:=fun _ => envelope 1 (1/(k:ℝ)) j)
    (fun X hX => by rw [uniform_layer H j X hX]),sum_const,nsmul_eq_mul,mul_comm]

theorem drift_eq (H : Graph n 2) (f : Coloring n k) :
    drift H f = ∑ E ∈ layer 2 H, noise f E := by
  have he : ∑ E ∈ layer 2 H, flag (¬rainbow f E) = ((frozen H f).card:ℝ) := by
    rw [flag_sum]
    congr 2
    ext E
    simp [frozen]
  simp only [noise,sum_sub_distrib,he,drift,sum_const,nsmul_eq_mul,mul_one_div]

theorem color_variance (hk : 0 < k) (H : Graph n 2) :
    (avg univ fun f : Coloring n k => drift H f ^ 2) ≤ (layer 2 H).card := by
  have ht (E) (hE : E ∈ layer 2 H) :
      (avg univ fun f : Coloring n k =>
        ∑ D ∈ layer 2 H, noise f E * noise f D) ≤ 1 := by
    rw [avg_sum,sum_eq_single_of_mem E hE]
    · exact noise_square hk _
    intro D hD he
    exact noise_cross hk (uniform_layer H _ E hE) (uniform_layer H _ D hD) (Ne.symm he)
  have hs := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,mul_one,← avg_sum] at hs
  simp only [drift_eq,sq,sum_mul_sum]
  exact hs

end
end Typical.Survival
