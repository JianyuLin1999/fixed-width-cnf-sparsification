import ReuseBasic

/-!
# The case in which a product of two covers is cheap
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

omit [DecidableEq V] in
theorem lower_price (ha : Based A U) (hq : 0 < q) (hb : 1 ≤ b) :
    4*b*bill q A ≤ bill (4*b*q) A := by
  rw [bill_sum,bill_sum,mul_sum]
  apply sum_le_sum
  intro E he
  have h₁ := card_pos.mpr (ha E he).1
  rw [mul_pow]
  have h₂ : 4*b ≤ (4*b)^E.card := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 4*b by linarith) h₁
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem join_accept (h₁ : accept W a P ≤ Real.exp (-(rateCurve i t*x)))
    (h₂ : accept W a Q ≤ Real.exp (-(rateCurve j t*y)))
    (hd : Disjoint U T) (hu : Off U P) (hv : Off T Q)
    (hi : 0 < i) (hj : 0 < j) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ x) (hw : z ≤ y) (hxy : z ≤ x*y) :
    accept W a (fun X => P X ∨ Q X) ≤ Real.exp (-(rateCurve (i+j) t*z)) := by
  have hm := rate_merge hi hj ht hx hy hz hw hxy
  have h₀ := chance_nn (mul_nonneg (rate_nn hi ht) hx)
  have h₀' := chance_nn (mul_nonneg (rate_nn hj ht) hy)
  have hp' : chance (rateCurve i t*x) ≤ 1-accept W a P := sub_le_sub_left h₁ 1
  have hh : chance (rateCurve j t*y) ≤ 1-accept W a Q := sub_le_sub_left h₂ 1
  have he := (hm.trans (mul_le_mul hp' hh h₀' (h₀.trans hp'))).trans_eq
    (off_add hd hu hv W a).symm
  unfold chance at he
  linarith

theorem stop (h : Based G U) (hu : Off U P)
    (hh : ∀ Y ⊆ W, Legal G Y → P Y) (hd : ∀ ⦃X Y⦄, P Y → X ⊆ Y → P X)
    (ha : accept W (4*b*q*t) P ≤ Real.exp (-(d*x)))
    (hb : 2*b^2*t*bill q G ≤ e) :
    Lists P U W q b t (Real.exp (e-d*x)) := by
  refine ⟨fun X => Real.exp e*testFn P X,?_,?_,?_⟩
  · intro v hv X
    by_cases hh : P X <;> simp [testFn,hu v hv,hh]
  · intro X _
    by_cases hp : P X
    · simp only [testFn,if_pos hp,mul_one]
      exact (direct h hh).relax (Real.exp_le_exp.mpr hb)
    simp only [testFn,if_neg hp,mul_zero]
    exact silent fun Y _ hh => hp (hd hh subset_union_left)
  · rw [law_scale,sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le

theorem Record.little (hp : Record P U W q b t i x) (hh : Record Q T W q b t j y)
    (hP : ReadTree P U i) (hQ : ReadTree Q T j) (hd : Disjoint U T)
    (hq : 0 < q) (hs : Scale b t (i+j)) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    Record (fun X => P X ∨ Q X) (U ∪ T) W q b t (i+j) (x*y) := by
  have hb : 0 < b := by linarith [hs.pos]
  have ha := hs.time
  have hr := hP.any hQ hd
  obtain ⟨hx,⟨A,hA,hf,hv⟩,h₁,_⟩ := hp
  obtain ⟨hy,⟨B,hB,hg,hw⟩,h₂,_⟩ := hh
  have h₃ := join_accept h₁ h₂ hd hP.outside hQ.outside hP.bound hQ.bound ha.le
    hx hy (show x*y ≤ x by nlinarith) (show x*y ≤ y by nlinarith) le_rfl
  have h₄ : ∀ X ⊆ W, Legal (pairFamily A B) X → (P X ∨ Q X) :=
    fun X hX h => ((pair_legal _ _ _).mp h).imp (hf X hX) (hg X hX)
  refine ⟨by positivity,⟨_,pair_based hA hB,h₄,?_⟩,h₃,?_⟩
  · rw [pair_bill hd hA hB]
    exact mul_le_mul hv hw (bill_pos (by positivity) B) hx
  have ht : 2*b^2*t*bill q (pairFamily A B) ≤ t/8*(x*y) := by
    rw [pair_bill hd hA hB]
    have hu := mul_le_mul ((lower_price hA hq hs.pos).trans hv)
      ((lower_price hB hq hs.pos).trans hw) (mul_nonneg (by positivity) (bill_pos hq.le B)) hx
    linarith [mul_le_mul_of_nonneg_left hu ha.le]
  refine (stop (pair_based hA hB) hr.outside h₄ (fun _ _ => hr.down) h₃ ht).mono (Real.exp_le_exp.mpr ?_)
  have h₅ : slope t (i+j) ≤ rateCurve (i+j) t - t/8 := by
    linarith [slope_upper hr.bound t,rate_lower hr.bound ha.le,hs.depth]
  linarith [mul_le_mul_of_nonneg_right h₅ (mul_nonneg hx hy)]

end
end Flagship.Containers.Routing.Reused
