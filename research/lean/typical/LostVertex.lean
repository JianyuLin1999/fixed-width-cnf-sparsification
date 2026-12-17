import CliqueTariff

/-!
# Count bad rows by deleting a bad vertex before specifying the anchor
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


def extraRows (B : Point n → Point n) (X : Point n) :=
  X.powerset.biUnion fun Y => (B Y).image fun v => insert v X

theorem extra_rows (B : Point n → Point n) (hx : X.card ≤ t)
    (hb : ∀ Y, ((B Y).card:ℝ) ≤ exceptionalSize t e) :
    ((extraRows B X).card:ℝ) ≤ 2^t * exceptionalSize t e := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (g:=fun _ => exceptionalSize t e) (fun Y _ =>
    (Nat.cast_le.mpr card_image_le).trans (hb Y))).trans
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hx) (size_pos _ _)

theorem Calibrated.reinsert (hc : Calibrated H j t x e)
    (hi : i ≤ t) (F : Finset (Point n)) (h : ℕ) :
    ((rare H F t i h e).card:ℝ) ≤
      (layer (i-1) H).card * (2^t * exceptionalSize t e) := by
  choose B hB hb using center_exceptions hc.size hc.common hc.nonnegative hc.error
    (by linarith [hc.small]) hc.comparison hc.square hi F
  have hs : rare H F t i h e ⊆ (layer (i-1) H).biUnion (extraRows B) := by
    intro X hx
    obtain ⟨_,_,hw⟩ := mem_biUnion.mp hx
    obtain ⟨Y,_,hy⟩ := mem_biUnion.mp hw
    obtain ⟨hX,hY,he⟩ := mem_filter.mp hy
    obtain ⟨v,hv,hvx,hvy⟩ := hb Y X (uniform_layer H _ _ hX) hY he
    obtain ⟨hm,hc⟩ := mem_filter.mp hX
    have h₁ : X.erase v ∈ layer (i-1) H := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono (erase_subset _ _)).trans (mem_filter.mp hm).2⟩,
        by rw [card_erase_of_mem hvx,hc]⟩
    have h₂ : Y ⊆ X.erase v := fun y hy => mem_erase.mpr ⟨by rintro rfl; exact hvy hy,hY hy⟩
    exact mem_biUnion.mpr ⟨_,h₁,mem_biUnion.mpr ⟨Y,mem_powerset.mpr h₂,
      mem_image.mpr ⟨v,hv,insert_erase hvx⟩⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun X hx => extra_rows B
    ((uniform_layer H _ X hx).le.trans (by omega)) hB)).trans_eq
  rw [sum_const,nsmul_eq_mul]

end
end Typical.Survival
