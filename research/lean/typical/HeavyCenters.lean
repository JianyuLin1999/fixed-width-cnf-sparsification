import CostStars

/-!
# Cost control by the number of vertices landing in a small upper degree tail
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


def heavyVertices (G : Finset (Point n)) (j : ℕ) (a : ℝ) :=
  univ.filter fun v => a*n < 8*j*(degreeAt G v:ℝ)

theorem heavy_size (hg : Uniform G 2) (hn : 0 < n) (j : ℕ) (a : ℝ) :
    vertexRate (heavyVertices G j a) * a ≤ 4*(edgeRate G*j) := by
  let U := heavyVertices G j a
  have hh : ∑ _v ∈ U, a*n ≤ ∑ v ∈ U, 8*j*(degreeAt G v:ℝ) :=
    sum_le_sum fun _ h => (mem_filter.mp h).2.le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hs : ∑ v ∈ U, (degreeAt G v:ℝ) ≤ 2*G.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => by positivity)).trans_eq
      (degree_sum hg)
  have he := hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold vertexRate edgeRate
  field_simp
  unfold U at he
  linarith only [he]

theorem degree_cap (hc : cleared j G) (ha : 0 ≤ a) (v : Fin n) :
    8*j*(degreeAt G v:ℝ) ≤ a*n + (16*n:ℝ)*flag (v ∈ heavyVertices G j a) := by
  by_cases h : v ∈ heavyVertices G j a
  · rw [flag_yes h]
    linarith [hc v,show 0 ≤ a*n by positivity]
  rw [flag_no h,mul_zero,add_zero]
  exact le_of_not_gt fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem sum_cap (hc : cleared j G) (ha : 0 ≤ a) (hx : X.card ≤ j)
    (hX : (X ∩ heavyVertices G j a).card ≤ l) (hl : 16*(l:ℝ) ≤ a*j) :
    8*j*(∑ v ∈ X, (degreeAt G v:ℝ)) ≤ 2*a*j*n := by
  have hh := sum_le_sum (s:=X) fun v _ => degree_cap hc ha v
  have he : @Finset.filter _ (Membership.mem (heavyVertices G j a))
      (fun _ => Classical.propDecidable _) X = X ∩ heavyVertices G j a := by ext v; simp
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,flag_sum,he] at hh
  have hc' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX)
    (by norm_num : (0:ℝ) ≤ 16)).trans hl
  linarith only [hh,mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity : 0 ≤ a*n)]

theorem light_of_few (hn : 0 < n) (hj : 0 < j) (hg : Uniform G 2) (hc : cleared j G)
    (hs : vertexRate S ≤ a/2) (ha : 0 ≤ a) (hl : 16*(l:ℝ) ≤ a*j) (hx : X.card = j)
    (hX : (X ∩ heavyVertices G j a).card ≤ l) :
    Light H (strike S G) 2 a X := by
  intro C hC _
  have h := sum_cap hc ha ((card_le_card hC).trans_eq hx)
    ((card_le_card (inter_subset_inter hC Subset.rfl)).trans hX) hl
  apply (strike_cost hg H S C).trans
  have he : (2/n:ℝ)*(∑ v ∈ C, (degreeAt G v:ℝ)) ≤ a/2 := by
    field_simp
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hj)
    linarith only [h]
  linarith only [he,hs]

end
end Typical.Survival
