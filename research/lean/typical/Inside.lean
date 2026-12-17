import PartialSharp

/-!
# Exponential tilt for cliques escaping the reconstructed region

A second application of the same one-sided interpolation controls the
entire exponential moment of the number of edges outside the region.
-/
namespace Typical.Escape
open Finset Blocks Face Extensions Signal
open scoped Classical
noncomputable section
variable {n k j p : ℕ} {X : Point n} {D R : Graph n k} {u z : ℝ}

def inside (R : Graph n k) (X : Point n) := density Rᶜ X
def away (D R : Graph n k) (j : ℕ) (u : ℝ) :=
  (layer j D).filter (fun X => inside R X ≤ 1-u)

@[simp] theorem mem_away : X ∈ away D R j u ↔ X ∈ layer j D ∧ inside R X ≤ 1-u :=
  mem_filter

theorem inside_nonneg (R : Graph n k) (X : Point n) : 0 ≤ inside R X := by
  unfold inside density missing
  positivity

theorem inside_total (R : Graph n k) (hx : k ≤ X.card) :
    density R X + inside R X = 1 := by
  have hs : edges n k X \ Rᶜ = edges n k X ∩ R := by ext; simp
  have hp : (0:ℝ) < X.card.choose k := Nat.cast_pos.mpr (Nat.choose_pos hx)
  rw [inside,density,density,← add_div,missing,missing,misses,misses,hs,← Nat.cast_add,
    card_sdiff_add_card_inter,edges_card,div_self hp.ne']

theorem inside_mul (R : Graph n k) (hk : k ≤ p) (hx : X.card = p) :
    (p.choose k:ℝ)*inside R X = missing Rᶜ X := by
  have hp : (0:ℝ) < p.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [inside,density,hx,mul_div_cancel₀ _ hp.ne']

def shaded (D R : Graph n k) (z : ℝ) (U : Point n) :=
  bit D U * (if ¬ has Rᶜ U then Real.exp (-z) else 1)

theorem shaded_range (D R : Graph n k) (hz : 0 ≤ z) (U : Point n) :
    shaded D R z U ∈ Set.Icc (0:ℝ) 1 := by
  have he := bit_le D U
  unfold shaded
  split
  · exact ⟨mul_nonneg he.1 (Real.exp_pos _).le,
      (mul_le_of_le_one_right he.1 (Real.exp_le_one_iff.mpr (by linarith))).trans he.2⟩
  rw [mul_one]
  exact he

theorem shaded_sum (D R Q : Graph n k) (z : ℝ) :
    ∑ e ∈ Q, shaded D R z e.val =
      Real.exp (-z)*(D ∩ (Q ∩ R)).card + (D ∩ (Q \ R)).card := by
  simp only [shaded,has_coe,mem_compl,not_not,mul_ite,mul_one]
  rw [sum_ite,filter_mem_eq_inter,← sum_mul,bit_sum,bit_sum,
    show (Q.filter (fun e => e ∉ R)) = Q \ R by ext; simp,mul_comm]

theorem product_bit {X : Point n} :
    (∏ U ∈ X.powersetCard k, bit D U) = if X ∈ solutions (edges n k) D then 1 else 0 := by
  have he : (∀ U ∈ X.powersetCard k, has D U) ↔ X ∈ solutions (edges n k) D := by
    rw [clique_iff]
    constructor
    · exact fun h e hs => has_coe.mp (h e.val (mem_powersetCard.mpr
        ⟨hs,(mem_powersetCard.mp e.property).2⟩))
    intro h U hu
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    let e : Edge n k := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
    exact has_coe.mpr (h e hs)
  simp only [bit,prod_ite_zero,prod_const_one,he]

theorem shaded_count (D R : Graph n k) (z : ℝ) (hk : k ≤ p) :
    mass p k (shaded D R z) =
      ∑ X ∈ layer p D, Real.exp (-(z*p.choose k) * inside R X) := by
  have he : (sets n p).filter (fun X => X ∈ solutions (edges n k) D) = layer p D := by
    ext X
    simp [layer,and_comm]
  rw [mass,← he,sum_filter]
  refine sum_congr rfl fun X hX => ?_
  have hcount : ((X.powersetCard k).filter (fun U => ¬ has Rᶜ U)).card = misses (edges n k) Rᶜ X :=
    by rw [← edge_shadow,card_image_of_injective _ Subtype.val_injective]; rfl
  simp only [shaded,prod_mul_distrib,product_bit,ite_mul,one_mul,zero_mul]
  rw [← prod_filter,prod_const,hcount,← Real.exp_nat_mul,neg_mul,mul_assoc,
    inside_mul R hk (mem_sets.mp hX)]
  simp [missing,mul_comm]

end
end Typical.Escape
