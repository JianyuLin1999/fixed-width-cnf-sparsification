import HullMatch

/-!
# Controlling the polynomial of a degree-limited graph by maximal matchings
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


omit [DecidableEq V] in
theorem binomial (X : Finset V) (p : ℝ) :
    (∑ Y ∈ X.powerset, p^Y.card) = (1+p)^X.card := by
  simpa only [prod_const] using (prod_one_add (f:=fun _ : V => p) X).symm

theorem fiber (hp : 0 ≤ p) (hk : U.card * p ≤ X.card)
    (hy : ∀ Y ∈ H, X ⊆ Y ∧ Y \ X ⊆ U) :
    (∑ Y ∈ H, p^Y.card) ≤ (Real.exp 1 * p)^X.card := by
  have hs : H.image (fun Y => Y \ X) ⊆ U.powerset := by
    intro F hf
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hf
    exact mem_powerset.mpr (hy Y hY).2
  have hi : Set.InjOn (fun Y => Y \ X) (↑H : Set (Finset V)) := by
    intro Y hY D hD he
    change Y \ X = D \ X at he
    rw [←union_sdiff_of_subset (hy Y hY).1,←union_sdiff_of_subset (hy D hD).1,he]
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun F => p^F.card) hs
    (fun _ _ _ => by positivity)
  rw [sum_image hi,binomial] at hl
  have hh : (1+p)^U.card ≤ (Real.exp 1)^X.card := by
    refine (pow_le_pow_left₀ (by positivity)
      (show 1+p ≤ Real.exp p by linarith [Real.add_one_le_exp p]) _).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp,mul_one]
    exact hk
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hl.trans hh) (by positivity))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun Y hY => by
    rw [←pow_add,card_sdiff_add_card_eq_card (hy Y hY).1])

theorem graph_bound (hr : ∀ E ∈ G, E.card ≤ 2) (hp : 0 ≤ p)
    (hd : ∀ v, (links G v).card * p ≤ 1) :
    Real.log (ordinary G p) ≤ Real.exp 2 * price (fun _ => p) G := by
  choose! M hm hm₁ hm₂ hm₃ using fun X (hx : X ∈ hull G) => matching hx
  let f := fun F : Finset V => (Real.exp 1*p)^F.card
  have h : ordinary G p ≤ ∏ F ∈ G, (1+f F) := by
    rw [ordinary,←sum_fiberwise_of_maps_to (t:=G.powerset)
      (g:=M) (fun X hx => mem_powerset.mpr (hm X hx)),prod_one_add]
    refine sum_le_sum fun T _ => ?_
    rcases {X ∈ hull G | M X = T}.eq_empty_or_nonempty with he|⟨X,hX⟩
    · rw [he,sum_empty]
      exact prod_nonneg fun _ _ => by unfold f; positivity
    obtain ⟨hx,rfl⟩ := mem_filter.mp hX
    have hs := card_biUnion (hm₁ X hx)
    unfold f
    rw [prod_pow_eq_pow_sum]
    change (span (M X)).card = ∑ E ∈ M X, E.card at hs
    rw [←hs]
    refine fiber hp (hood_size hr hp hd _) fun Y hy => ?_
    obtain ⟨hy',h⟩ := mem_filter.mp hy
    rw [←h]
    exact ⟨hm₂ Y hy',hm₃ Y hy'⟩
  have h₁ : 1 ≤ ordinary G p := by rw [←constant];exact poly_one (fun _ => hp) _
  refine (Real.log_le_log (by linarith) h).trans ?_
  have h₂ : ∀ E, 0 ≤ f E := by intro E; unfold f; positivity
  rw [Real.log_prod (fun E _ => by linarith [h₂ E]),price,mul_sum]
  refine sum_le_sum fun E he => ?_
  refine (Real.log_le_sub_one_of_pos (by linarith [h₂ E] : 0 < 1+f E)).trans ?_
  rw [add_sub_cancel_left,prod_const]
  unfold f
  rw [mul_pow,←Real.exp_nat_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by exact_mod_cast hr E he))
    (by positivity)


end Growth
end
end Flagship.Containers.Fragments
