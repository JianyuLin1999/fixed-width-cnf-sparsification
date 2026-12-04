import BlockOptions
import Charging
import FixedWidthActivation

/-! A common finite probability space for all omitted clauses. No independence
hypothesis on distinct witnesses is needed. All probabilities are counting measures. -/
namespace ExactWidth.Mark
open Finset ExactSparsification.Charging
open scoped Classical
abbrev Colors (k t : ℕ) := Fin t → Fin (2*k)
def marked {k t : ℕ} (m : Colors k t) (i : Fin t) : Prop := (m i).val = 0

noncomputable def order {k t : ℕ} (m : Colors k t) : Phase3.BlockOptions.Order t := by
  classical
  let p := fun j => ¬ marked m j
  let lhs := {j // p j}
  let rhs := {j // ¬ p j}
  let n := Fintype.card lhs
  let b := Fintype.card rhs
  have card : n+b=t := by
    simpa [n,b,lhs,rhs] using Fintype.card_congr (Equiv.sumCompl p)
  exact ((Equiv.sumCompl p).symm.trans
    ((Fintype.equivFin lhs).sumCongr (Fintype.equivFin rhs))).trans
    (finSumFinEquiv.trans (finCongr card))

theorem order_lt {k t : ℕ} (m : Colors k t) {i j : Fin t}
    (hj : ¬marked m j) (hi : marked m i) : order m j < order m i := by
  classical
  have hx : ¬ ¬ marked m i := fun h => h hi
  simp only [order, Equiv.trans_apply, Equiv.sumCongr_apply, finCongr_apply, Fin.cast_lt_cast]
  erw [Equiv.sumCompl_symm_apply_of_pos (p:=fun v => ¬ marked m v) hj,
       Equiv.sumCompl_symm_apply_of_neg (p:=fun v => ¬ marked m v) hx]
  simp only [Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  change ((Fintype.equivFin {v // ¬marked m v}) ⟨j,hj⟩).val < _ + ((Fintype.equivFin {v // ¬¬marked m v}) ⟨i,hx⟩).val
  exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)

private theorem uniform_hit {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ m : A, ((Fintype.card A : ℝ)⁻¹) * hit (P m)) =
      ((univ.filter P).card : ℝ)/(Fintype.card A : ℝ) := by
  classical
  have h : ∑ x : A, hit (P x) = ((univ.filter P).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases yes : P i <;> simp [hit,yes]
  rw [← Finset.mul_sum, h, div_eq_mul_inv, mul_comm]

private theorem global_count (k t : ℕ) (hk : 2 ≤ k) (i : Fin t)
    (U : Finset (Fin t)) (hi : i∈U) :
    (univ.filter (fun m : Colors k t => marked m i ∧ ∀ j∈U, j ≠ i → ¬marked m j)).card =
      (2*k-1)^(U.card-1)*(2*k)^(t-U.card) := by
  classical
  let z : Fin (2*k) := ⟨0,by omega⟩
  let choices (j : Fin t) : Finset (Fin (2*k)) :=
    if j∈U then (if j=i then {z} else univ.erase z) else univ
  have hzero (v : Fin (2*k)) : v=z ↔ v.val=0 := Fin.ext_iff
  have hpool : (univ.filter (fun m : Colors k t => marked m i ∧ ∀ j∈U, j ≠ i → ¬marked m j))
        = Fintype.piFinset choices := by
    ext m
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨center,other⟩ j
      by_cases hU : j∈U
      · by_cases ji : j=i
        · subst j; simpa [choices,hi,hzero,marked] using center
        · simpa [choices,hU,ji,hzero,marked] using other j hU ji
      · simp [choices,hU]
    · intro hs
      refine ⟨?_,?_⟩
      · simpa [choices,hi,hzero,marked] using hs i
      · intro j hj ji
        simpa [choices,hj,ji,hzero,marked] using hs j
  rw [hpool,Fintype.card_piFinset]
  have hcard (j : Fin t) : (choices j).card =
      if j∈U then (if j=i then 1 else 2*k-1) else 2*k := by
    by_cases hj : j∈U <;> by_cases ji : j=i <;> simp [choices,hj,ji,hi]
  simp_rw [hcard]
  rw [Finset.prod_ite]
  have hf : (univ.filter (fun x : Fin t => x∈U)) = U := by ext; simp
  have hc : (univ.filter (fun x : Fin t => x∉U)).card = t-U.card := by
    have h : (univ.filter (fun x : Fin t => x∉U)) = univ \ U := by ext; simp
    simp [h,card_sdiff_of_subset (subset_univ U)]
  rw [hf, Finset.prod_ite]
  have hne : (U.filter (fun j => ¬ j = i)) = U.erase i := by ext; simp [and_comm]
  simp [hne, hc,card_erase_of_mem hi]

theorem mark_mass (k t : ℕ) (hk : 2 ≤ k) (i : Fin t) :
    (∑ m : Colors k t, ((Fintype.card (Colors k t) : ℝ)⁻¹) * hit (marked m i)) =
        (1:ℝ)/(2*k) := by
  classical
  rw [uniform_hit]
  have h := global_count k t hk i {i} (by simp)
  simp only [mem_singleton,card_singleton,Nat.sub_self,pow_zero,one_mul] at h
  have hh : (univ.filter (fun m : Colors k t => marked m i)).card = (2*k)^(t-1) := by
    simpa using h
  rw [hh]
  have ht : t=t-1+1 := by have := i.isLt; omega
  have ci : Fintype.card (Colors k t) = (2*k)^(t-1)*(2*k) := by
    simp only [Colors,Fintype.card_fun,Fintype.card_fin, ←pow_succ]; exact congrArg ((2*k)^·) ht
  rw [ci]
  push_cast
  have : (0:ℝ)<(2*(k:ℝ)) := by positivity
  field_simp

theorem event_mass (k t : ℕ) (hk : 2 ≤ k) (i : Fin t) (U : Finset (Fin t))
    (hi : i∈U) (hu : U.card≤k) :
    (1:ℝ)/(4*k) ≤ ∑ m : Colors k t, ((Fintype.card (Colors k t) : ℝ)⁻¹) *
         hit (marked m i ∧ ∀ j∈U, j ≠ i → ¬marked m j) := by
  classical
  rw [uniform_hit]
  let P : Colors k t → Prop := fun m => marked m i ∧ ∀ j∈U, j ≠ i → ¬marked m j
  let B : Finset (Colors k t) := univ.filter P
  change (1:ℝ)/(4*k) ≤ (B.card : ℝ) / _
  have cardB : B.card = (2*k-1)^(U.card-1)*(2*k)^(t-U.card) := by
    convert global_count k t hk i U hi using 1
  rw [cardB]
  have uc : 0<U.card := card_pos.mpr ⟨i,hi⟩
  have ut : U.card≤t := by simpa using card_le_card (subset_univ U)
  have colors : 2*k-1+1=2*k := by omega
  have act := FixedWidthActivation.activation_count (2*k-1) (U.card-1) (by omega)
  rw [FixedWidthActivation.colorings_count,FixedWidthActivation.hit_count,colors,
        show U.card - 1 + 1 = U.card by omega] at act
  have count : Fintype.card (Colors k t) ≤
      (4*k)*((2*k-1)^(U.card-1)*(2*k)^(t-U.card)) := by
    simp only [Colors,Fintype.card_fun,Fintype.card_fin]
    calc (2*k)^t = (2*k)^U.card*(2*k)^(t-U.card) := by rw [←pow_add]; congr 1; omega
         _ ≤ _ := by
           have h := Nat.mul_le_mul_right ((2*k)^(t-U.card)) act
           nlinarith only [h]
  have nn : (0:ℝ) < (Fintype.card (Colors k t):ℝ) := by
    simp only [Colors,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    positivity
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<4*k) nn).2
  rw [one_mul]
  exact_mod_cast count.trans_eq (Nat.mul_comm _ _)

end ExactWidth.Mark
