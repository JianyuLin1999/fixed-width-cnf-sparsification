import RegionChoice

/-!
# From positive inputs to two edge weights

The selected region has weight 1/2 and its complement has weight
exp(-z)/2. These weights dominate the discovered edges in the
one-sided test order, up to the fixed test tolerance.
-/
namespace Typical.Face
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k p : ℕ} {z θ : ℝ} {H D R Q : Graph n k}

def has (D : Graph n k) (X : Point n) : Prop := X ∈ D.image Subtype.val
def bit (D : Graph n k) (X : Point n) : ℝ := if has D X then 1 else 0
def tint (z : ℝ) := Real.exp (-z)/2
def paint (R : Graph n k) (z : ℝ) (X : Point n) : ℝ :=
  if has R X then 1/2 else tint z

@[simp] theorem has_coe {e : Edge n k} : has D e.val ↔ e ∈ D := by
  simp [has]

theorem bit_le (D : Graph n k) (X : Point n) :
    bit D X ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit
  split <;> simp

theorem tint_pos (z : ℝ) : 0 < tint z := by unfold tint; positivity
theorem tint_le (hz : 0 ≤ z) : tint z ≤ 1/2 :=
  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)) (by norm_num)
theorem paint_le (R : Graph n k) (hz : 0 ≤ z) (X : Point n) :
    paint R z X ∈ Set.Icc (0:ℝ) 1 := by
  unfold paint
  split
  · constructor <;> norm_num
  · exact ⟨(tint_pos z).le,(tint_le hz).trans (by norm_num)⟩

theorem bit_sum (D Q : Graph n k) :
    ∑ e ∈ Q, bit D e.val = ((D ∩ Q).card:ℝ) := by
  simp only [bit,has_coe,sum_boole,filter_mem_eq_inter,inter_comm]

theorem paint_sum (R Q : Graph n k) (z : ℝ) :
    ∑ e ∈ Q, paint R z e.val = ((Q ∩ R).card:ℝ)/2 + tint z * (Q \ R).card := by
  simp only [paint,has_coe]
  rw [sum_ite,filter_mem_eq_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have he : (Q.filter fun e => e ∉ R) = Q \ R := by ext; simp
  rw [he]
  ring

theorem bit_count (D : Graph n k) (p : ℕ) :
    mass p k (bit D) = ((layer p D).card:ℝ) := by
  have ht (X : Point n) : (∀ U ∈ X.powersetCard k, has D U) ↔ X ∈ solutions (edges n k) D := by
    rw [clique_iff]
    constructor
    · exact fun h e hs => has_coe.mp (h e.val (mem_powersetCard.mpr
        ⟨hs,(mem_powersetCard.mp e.property).2⟩))
    intro h U hu
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    let e : Edge n k := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
    exact has_coe.mpr (h e hs)
  have eq : ((sets n p).filter (fun X => X ∈ solutions (edges n k) D)) = layer p D := by
    ext X
    simp [layer,and_comm]
  unfold mass bit
  simp_rw [prod_ite_zero,prod_const_one,ht]
  rw [sum_boole,eq]

theorem edge_shadow (D : Graph n k) (X : Point n) :
    (edges n k X \ D).image Subtype.val =
      (X.powersetCard k).filter (fun U => ¬ has D U) := by
  ext U
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hn⟩ := mem_sdiff.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨(mem_filter.mp hs).2,(mem_powersetCard.mp e.property).2⟩,mt has_coe.mp hn⟩
  · intro h
    obtain ⟨hu,hn⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    let e : Edge n k := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
    exact mem_image.mpr ⟨e,mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,hs⟩,mt has_coe.mpr hn⟩,rfl⟩

theorem paint_count (R : Graph n k) (z : ℝ) (p : ℕ) :
    (2:ℝ)^(p.choose k) * mass p k (paint R z) =
      ∑ X ∈ sets n p, Real.exp (-z * missing R X) := by
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have hc := mem_sets.mp hX
  have hfac (U : Point n) :
      2 * paint R z U = if ¬ has R U then Real.exp (-z) else 1 := by
    unfold paint tint
    by_cases h : has R U <;> simp [h]
    ring
  have hcount : ((X.powersetCard k).filter (fun U => ¬ has R U)).card = misses (edges n k) R X :=
    by rw [← edge_shadow,card_image_of_injective _ Subtype.val_injective]; rfl
  rw [← hc,← card_powersetCard (n:=k) (s:=X),← prod_const,← prod_mul_distrib]
  simp_rw [hfac]
  rw [← prod_filter,prod_const,hcount,← Real.exp_nat_mul, mul_comm]
  rfl

theorem controlled (hn : k ≤ n) (ht : 0 < θ)
    (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H) (hq : Q ∈ tests n k) :
    ∑ e ∈ Q, (bit D e.val - paint (region (tint z) θ D) z e.val) ≤
      2 * θ * n.choose k := by
  let R := region (tint z) θ D
  have hr : R ∈ regions n k ⌊1/θ⌋₊ := region_small D hn (tint_pos _).le ht
  have hu : ((D ∩ (Q \ R)).card:ℝ) ≤ tint z * (Q \ R).card + θ*n.choose k :=
    uncovered D (tint z) ht.le hq
  have hh' := hh _ (inter_region hq hr)
  have h1 : ((D ∩ (Q ∩ R)).card:ℝ) ≤ (Q ∩ R).card / 2 + θ * n.choose k :=
    le_trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter hd Subset.rfl))) hh'
  have h2 : ((D ∩ (Q \ R)).card:ℝ) + ((D ∩ (Q ∩ R)).card:ℝ) = (D ∩ Q).card := by
    rw [← inter_sdiff_assoc, ← inter_assoc, ← Nat.cast_add, card_sdiff_add_card_inter]
  rw [sum_sub_distrib,bit_sum,paint_sum]
  change ((D ∩ Q).card:ℝ) - (((Q ∩ R).card:ℝ)/2 + tint z * (Q \ R).card) ≤ _
  linarith

theorem accurate (hn : k ≤ n) (ht : 0 < θ) (htz : θ ≤ z/2)
    (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H) :
    ((H \ D) ∩ region (tint z) θ D).card ≤ Signal.allowance z (n.choose k) := by
  let R := region (tint z) θ D
  have hr : R ∈ regions n k ⌊1/θ⌋₊ := region_small D hn (tint_pos _).le ht
  have hc : ((R.card:ℝ)) ≤ n.choose k := Nat.cast_le.mpr ((card_le_univ _).trans_eq (edge_count _ _))
  have h1 : tint z * R.card ≤ ((D ∩ R).card:ℝ) :=
    le_trans (le_add_of_nonneg_right (by positivity)) (gains D _ (show ℝ from θ))
  have h2 : ((H \ D) ∩ R).card + (D ∩ R).card = (H ∩ R).card := by
    have he : (H \ D) ∩ R = (H ∩ R) \ (D ∩ R) := by ext; simp; tauto
    rw [he]
    exact card_sdiff_add_card_eq_card (inter_subset_inter hd Subset.rfl)
  have h3 : (((H \ D) ∩ R).card:ℝ) + ((D ∩ R).card:ℝ) = (H ∩ R).card := by
    exact_mod_cast h2
  have htint : (1-z)/2 ≤ tint z := by
    unfold tint
    linarith [Real.add_one_le_exp (-z)]
  apply Nat.le_floor
  change (((H \ D) ∩ R).card:ℝ) ≤ z * n.choose k
  linarith [hh R hr, mul_le_mul_of_nonneg_right htint (Nat.cast_nonneg R.card (α:=ℝ)),
    mul_le_mul_of_nonneg_right htz (Nat.cast_nonneg (n.choose k) (α:=ℝ)),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ z by linarith)]

end
end Typical.Face
