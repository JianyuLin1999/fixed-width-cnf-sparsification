import Containers

/-!
# Bernoulli weights conditioned on legality

The common factor (1-p)^|V| cancels. The unnormalized mass of a legal set Y
is (p/(1-p))^|Y|. The empty set contributes one unless there is an empty edge.
-/

noncomputable section
namespace Flagship.Containers
open Finset
open scoped Classical

variable {V : Type*}

def bWeight (p : ℝ) (B : Graph V) (Y : Finset V) : ℝ :=
  if Legal B Y then (p / (1-p)) ^ Y.card else 0

variable [Fintype V] [DecidableEq V]

def Z (p : ℝ) (B : Graph V) : ℝ := ∑ Y, bWeight p B Y

def mu (p : ℝ) (B : Graph V) (Y : Finset V) : ℝ := bWeight p B Y / Z p B

variable {B C : Graph V} {p β : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem bWeight_nonneg (hp : 0 < p) (hp' : p < 1/2) (B : Graph V) (Y : Finset V) :
    0 ≤ bWeight p B Y := by
  have h : 0 < 1-p := by linarith
  unfold bWeight
  split <;> positivity

omit [DecidableEq V] in
theorem Z_one_le (hp : 0 < p) (hp' : p < 1/2) (hB : ∅ ∉ B) : 1 ≤ Z p B := by
  have he : Legal B ∅ := by
    intro E he hs
    have : E = ∅ := eq_empty_of_forall_notMem fun i hi => notMem_empty i (hs hi)
    exact hB (this ▸ he)
  have h : bWeight p B ∅ ≤ Z p B :=
    single_le_sum (f := bWeight p B) (fun Y _ => bWeight_nonneg hp hp' _ Y) (mem_univ ∅)
  simpa [bWeight, he] using h

omit [DecidableEq V] in
theorem Z_le_exp (B : Graph V) (hp : 0 < p) (hp' : p < 1/2) :
    Z p B ≤ Real.exp (2*p*Fintype.card V) := by
  have h : 0 < 1-p := by linarith
  have hq : p/(1-p) ≤ 2*p := by
    rw [div_le_iff₀ h]
    nlinarith
  calc
    _ ≤ ∑ Y : Finset V, (2*p)^Y.card := by
      apply sum_le_sum
      intro Y _
      unfold bWeight
      split
      · exact pow_le_pow_left₀ (by positivity) hq _
      · positivity
    _ = (1 + 2*p) ^ Fintype.card V := by
      simpa using (prod_one_add (f := fun _ : V => 2*p) univ).symm
    _ ≤ _ := by
      rw [mul_comm (2*p), Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp (2*p)

omit [DecidableEq V] in
theorem Z_mono (hp : 0 < p) (hp' : p < 1/2) (h : ∀ Y, Legal B Y → Legal C Y) :
    Z p B ≤ Z p C := by
  apply sum_le_sum
  intro Y _
  by_cases hY : Legal B Y
  · simp [bWeight, hY, h Y hY]
  · simpa only [bWeight,if_neg hY] using bWeight_nonneg hp hp' C Y

omit [Fintype V] in
theorem legal_shift (B : Graph V) (U Y : Finset V) :
    Legal (B.image fun E => E \ U) Y ↔ Legal B (Y ∪ U) := by
  constructor
  · intro h E he hs
    apply h _ (mem_image_of_mem (fun E => E \ U) he)
    intro i hi
    obtain ⟨hi, hu⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hs hi)).resolve_right hu
  · intro h F hf hs
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    apply h E he
    intro i hi
    by_cases hu : i ∈ U
    · exact mem_union_right _ hu
    · exact mem_union_left _ (hs (mem_sdiff.mpr ⟨hi,hu⟩))

omit [DecidableEq V] in
theorem mu_total (hp : 0 < p) (hp' : p < 1/2) (hB : ∅ ∉ B) :
    (∑ Y, mu p B Y) = 1 := by
  have hZ : 0 < Z p B := zero_lt_one.trans_le (Z_one_le hp hp' hB)
  unfold mu
  rw [← sum_div]
  exact div_self hZ.ne'

theorem Z_shift (hp : 0 < p) (hp' : p < 1/2) (hB : ∅ ∉ B) (U : Finset V) :
    Z p (B.image fun E => E \ U) = Z p B * (1-deficit B (mu p B) U) := by
  have hZ : 0 < Z p B := zero_lt_one.trans_le (Z_one_le hp hp' hB)
  rw [← mu_total hp hp' hB, deficit, avg, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro Y _
  by_cases h : Legal B (Y ∪ U)
  · have hy := h.mono (show Y ⊆ Y ∪ U from subset_union_left)
    rw [mark_false (not_not.mpr h), mul_zero, sub_zero, mu, mul_div_cancel₀ _ hZ.ne']
    simp [bWeight,legal_shift,h,hy]
  · simp [bWeight,legal_shift,h]

theorem mu_terminal (hp : 0 < p) (hp' : p < 1/2) (hB : ∅ ∉ B) (hβ : 0 ≤ β)
    (stop : ∀ E ∈ B, ∀ U : Finset V, U.Nonempty → U ⊂ E →
      deficit B (mu p B) U ≤ β * U.card)
    (rank : ∀ E ∈ B, β * E.card ≤ 1/8) :
    Terminal B (mu p B) p β := by
  have hZ : 0 < Z p B := zero_lt_one.trans_le (Z_one_le hp hp' hB)
  refine ⟨fun Y => div_nonneg (bWeight_nonneg hp hp' _ _) hZ.le,
    mu_total hp hp' hB, ?_, ?_, hp, hβ, stop, rank⟩
  · intro Y h
    simp [mu,bWeight,h]
  · intro Y u hu h
    have hy := h.mono (subset_insert u Y)
    have hq : p / (1-p) = p * (1 + p / (1-p)) := by
      have hn : 1-p ≠ 0 := by linarith
      field_simp
      ring
    simp only [mu, bWeight, if_pos h, if_pos hy, card_insert_of_notMem hu, pow_succ]
    calc
      _ = (p / (1-p)) ^ Y.card * (p * (1 + p / (1-p))) / Z p B := by
        rw [← hq]
      _ = _ := by ring

end Flagship.Containers
