import BinaryLoad

/-!
# Only a small family of words can discard many positive pairs
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


theorem Scene.missing (ha : Scene G Y W I z) (hi : i ∈ I) (hy : Regular Y N a ρ) :
    h*h ≤ load Y G i + h * (2*(dirty G Y I z i).card + (a*N+1)) := by
  let D := dirty G Y I z i
  let f := fun v => degree (G ∩ input m Y) (pos i v)
  have hc := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ,Fintype.card_fin] at hc
  have h1 : ∑ _v ∈ univ \ D, h ≤ ∑ v ∈ univ \ D, (f v + (D.card + (a*N+1))) := by
    apply sum_le_sum
    intro v hv
    rw [← Nat.add_assoc]
    exact ha.degree_bound hi hy (mem_sdiff.mp hv).2
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h1
  have h2 : ∑ v ∈ univ \ D, f v ≤ load Y G i := sum_le_sum_of_subset (subset_univ _)
  have h3 : (univ \ D).card * (D.card + (a*N+1)) ≤ h * (D.card + (a*N+1)) :=
    Nat.mul_le_mul_right _ (by omega)
  change h*h ≤ load Y G i + h * (2*D.card + (a*N+1))
  nlinarith [congrArg (· * h) hc]

def deficient (Y : Alphabet h M) (G : CNF (m*h)) (δ : ℝ) : Finset (Fin m) :=
  univ.filter fun i => (load Y G i:ℝ) < (1-δ)*(h:ℝ)^2

structure Design (Y : Alphabet h M) (B δ : ℝ) : Prop where
  blocks : 2 ≤ h
  alphabet : 0 < M
  bias : 1 ≤ B
  data : ∃ (N a T : ℕ) (ρ : ℝ), Regular Y N a ρ ∧ Slack h M N a T (B/M) ∧
    0 < ρ*h ∧ a*N + 1 < h ∧ 2*((2*(T:ℝ)+1)*(ρ*h)) + (a:ℝ)*N+1 ≤ δ*h

theorem Design.positive (hd : Design Y B δ) (m : ℕ) : positiveInput 2 (Binary.input m Y) := by
  obtain ⟨_,_,_,_,hy,_,_,hh,_⟩ := hd.data
  exact hy.full hh m

theorem Scene.dense (ha : Scene G Y W I z) (hd : Design Y B δ)
    (hf : Flat I W (B/M)) (hi : i ∈ I) : i ∉ deficient Y G δ := by
  obtain ⟨N,a,T,ρ,hy,hs,hp,_,hsz⟩ := hd.data
  have h1 := ha.few hf hy hs hd.blocks hi hp
  have h2 := ha.missing hi hy
  have h3 : (h:ℝ)*h ≤ (load Y G i:ℝ) +
      h * (2*((dirty G Y I z i).card:ℝ) + (a*N+1:ℝ)) := by exact_mod_cast h2
  intro hw
  have h4 := (mem_filter.mp hw).2
  nlinarith [mul_le_mul_of_nonneg_left (show 2*((dirty G Y I z i).card:ℝ) +
    (a*N+1:ℝ) ≤ δ*h by linarith) (Nat.cast_nonneg (α := ℝ) h)]

def words (Y : Alphabet h M) (G : CNF (m*h)) :=
  univ.filter fun w => sample Y w ∈ sol G

theorem Design.retention (hd : Design Y B δ) (hw : width 2 G) (hs : sol G ⊆ sol (input m Y)) :
    ((words Y G).card:ℝ)*B^(deficient Y G δ).card ≤ (M:ℝ)^m := by
  by_contra! h
  obtain ⟨I,Z,hz,⟨z,hz'⟩,hf,⟨i,hi⟩,hl⟩ := section_exists hd.alphabet hd.bias h
  have ha : Scene G Y Z I z := ⟨hw,hs,hf,hz',fun _ hh => (mem_filter.mp (hz hh)).2⟩
  exact ha.dense hd hl (mem_inter.mp hi).2 (mem_inter.mp hi).1

end
end Flagship.Binary
