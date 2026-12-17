import ReachPacking

/-!
# Counting intersections of fixed size under a uniform link estimate
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a s δ b u c z M R : ℝ} {m k n r i h j d : ℕ}


theorem damped_sum (hk : 0 < k) (hM : 1 ≤ M) (hR : 32*k*M ≤ R) :
    1 ≤ R^k/(16*M) ∧ (1+R)^k-R^k ≤ R^k/(16*M) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ R := by nlinarith
  have hr' : 0 < R := by linarith
  have hm : 0 < M := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact le_trans (by nlinarith) (le_self_pow₀ hr hk.ne')
  have hq : (k:ℝ) * (1/R) ≤ 1/(32*M) := by
    field_simp
    linarith
  have hc : 1/(32*M) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have he : (1/R+1)^k ≤ 1+1/(16*M) := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k).trans ?_
    rw [←Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr hq).trans
      ((Real.exp_bound_div_one_sub_of_interval (by positivity) hc).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    field_simp
    linarith
  rw [show (1:ℝ)+R = (1/R+1)*R by field_simp,mul_pow]
  refine (sub_le_sub_right (mul_le_mul_of_nonneg_right he (show 0 ≤ R^k by positivity)) _).trans ?_
  exact le_of_eq (by ring)

theorem subset_sum (F : Finset V) (R : ℝ) :
    ∑ S ∈ F.powerset.erase ∅, R^(F.card-S.card) = (1+R)^F.card-R^F.card := by
  have hp := prod_add (fun _ : V => (1:ℝ)) (fun _ => R) F
  simp only [prod_const,one_pow,one_mul] at hp
  rw [hp]
  have he := add_sum_erase F.powerset (fun S => R^(F \ S).card) (by simp : ∅ ∈ F.powerset)
  rw [sdiff_empty] at he
  have hr := sum_congr (s₁:=F.powerset.erase ∅) rfl
    (fun S hs => congrArg (R ^ ·) (card_sdiff_of_subset (mem_powerset.mp (mem_erase.mp hs).2)))
  rw [←hr]
  linarith

def sectionAt (A : Graph V) (S : Finset V) :=
  (A.filter (S ⊆ ·)).image (· \ S)

theorem section_card (A : Graph V) (S : Finset V) :
    (sectionAt A S).card = (A.filter (S ⊆ ·)).card := by
  apply card_image_of_injOn
  intro F hf E he h
  have h₁ := (mem_filter.mp hf).2
  have h₂ := (mem_filter.mp he).2
  simpa [sdiff_union_of_subset h₁,sdiff_union_of_subset h₂] using congrArg (· ∪ S) h

theorem overlap (hp : 0 ≤ p) (ha : ∀ E ∈ A, E.card = F.card)
    (hs : ∀ S ∈ F.powerset.erase ∅,
      (sectionAt A S).card*p^(F.card-S.card) ≤ R^(F.card-S.card)) (hb : B ⊆ A) :
    boost id B F p ≤ (1+R)^F.card-R^F.card := by
  have ht : ∀ E ∈ neighbors id B F, E ∩ F ∈ F.powerset.erase ∅ := by
    intro E he
    exact mem_erase.mpr ⟨(mem_filter.mp he).2.ne_empty,mem_powerset.mpr inter_subset_right⟩
  rw [boost,←sum_fiberwise_of_maps_to (g:=fun E => E ∩ F) ht,←subset_sum]
  refine sum_le_sum fun S hS => ?_
  refine le_trans ?_ (hs S hS)
  rw [section_card]
  let L := (neighbors id B F).filter fun E => E ∩ F = S
  have hl : L ⊆ A.filter (S ⊆ ·) := by
    intro E he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hb (mem_filter.mp he).1,he' ▸ inter_subset_left⟩
  have hu : ∀ E ∈ L, (E \ F).card = F.card-S.card := by
    intro E he
    have hE := (mem_filter.mp (hl he)).1
    rw [←ha E hE,←(mem_filter.mp he).2,←card_sdiff_of_subset inter_subset_left]
    simp
  refine le_trans (b:=∑ _ ∈ L,p^(F.card-S.card))
    (le_of_eq (sum_congr rfl fun E he => by simp only [id,hu _ he])) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hl) (by positivity)

end
end Flagship.Containers.Routing.Sprinkle.Heredity
