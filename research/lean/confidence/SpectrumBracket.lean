import SpectrumAttained

/-!
# Two exponential brackets determined by the minimum deficits
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem deficit_lower (ht : 0 ≤ t) (hd : (tolerances r k T j).Nonempty) :
    j * exp (-(t*deficit r k T j)) ≤ envelope r k T t := by
  obtain ⟨n,⟨hn,hk⟩,A,hA,_,u,hu,he⟩ := mem_tolerances.mp (deficit_mem hd)
  have h₁ := mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ A.card by exact_mod_cast hA) (exp_pos (-(t*deficit r k T j))).le
  conv_rhs at h₁ => rw [←nsmul_eq_mul,←sum_const]
  refine h₁.trans (le_trans ?_ (hu.score_le hn hk ht))
  unfold score
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => (exp_pos _).le))
  apply sum_le_sum
  intro i hi
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [he i hi]) ht))

theorem small_columns {u : Row n → ℝ} (hn : 1 ≤ n) (hk : n ≤ k)
    (hu : Panel r T n u) (hd : (tolerances r k T (j+1)).Nonempty) :
    (univ.filter fun i => (∑ D ∈ column i, u D)-T < deficit r k T (j+1)).card ≤ j := by
  let f (i : Fin n) := (∑ D ∈ column i, u D)-T
  let A := univ.filter fun i => f i < deficit r k T (j+1)
  by_contra! ha
  have hh : j+1 ≤ A.card := ha
  obtain ⟨i,hi,hi'⟩ := exists_max_image A f (card_pos.mp (by omega))
  have h₁ := (mem_filter.mp hi).2
  obtain ⟨_,_,_,_,h₂,_⟩ := mem_tolerances.mp (deficit_mem hd)
  refine (not_le_of_gt h₁) (deficit_le (mem_tolerances.mpr
    ⟨n,⟨hn,hk⟩,A,hh,⟨sub_nonneg.mpr (hu.column i),h₁.le.trans h₂.2⟩,u,hu,?_⟩))
  intro a ha
  exact sub_le_iff_le_add'.mp (hi' a ha)

theorem deficit_upper (hr : 1 ≤ r) (hT : 0 ≤ T) (hk : 1 ≤ k) (ht : 0 ≤ t)
    (hd : (tolerances r k T (j+1)).Nonempty) :
    envelope r k T t ≤ j + ((k:ℝ)-j) * exp (-(t*deficit r k T (j+1))) := by
  obtain ⟨n,hn,hk',u,hu,he⟩ := maximize hr hT hk t
  let d := deficit r k T (j+1)
  let p (i : Fin n) := exp (-(t*((∑ D ∈ column i, u D)-T)))
  let A := univ.filter fun i => (∑ D ∈ column i, u D)-T < d
  have ha : (A.card:ℝ) ≤ j := by exact_mod_cast small_columns hn hk' hu hd
  have h₁ : (∑ i ∈ A, p i) ≤ A.card := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ =>
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (sub_nonneg.mpr (hu.column i)))))).trans ?_
    simp
  have h₂ : (∑ i ∈ univ \ A, p i) ≤ (n-A.card:ℝ) * exp (-(t*d)) := by
    have hh : ((univ \ A).card:ℝ) + A.card = n := by
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ A)).trans
        (card_univ.trans (Fintype.card_fin _))
    rw [←eq_sub_iff_add_eq.mpr hh,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    have h₃ := le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h₃ ht))
  have h₃ : exp (-(t*d)) ≤ 1 := by
    obtain ⟨δ,hδ⟩ := hd
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (deficit_bounds hδ).1))
  rw [←he]
  change (∑ i, p i) ≤ (j:ℝ)+((k:ℝ)-j) * exp (-(t*d))
  rw [←sum_sdiff (subset_univ A)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ k by exact_mod_cast hk') (exp_pos (-(t*d))).le,
    mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₃)]

end
end Flagship.Containers.Routing.Precision.Spectrum
