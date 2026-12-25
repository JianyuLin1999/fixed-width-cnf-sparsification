import SpectrumExchange
import SpectrumCores

/-!
# Truncating the list before the exchange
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

theorem select_panel {C : Finset V → Finset V} {F : Finset V → Graph V}
    {e : Finset V → ℝ} (hw : ∀ v, 0 < w v) (hr : 1 ≤ r)
    (hH : ranked H W r) (hc : Costly H w T) (hT : 0 ≤ T)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hδ : (k:ℝ)*(4*δ^2)+δ ≤ 1)
    (hk : 1 ≤ k) (hn : A.card ≤ k) (ht : 0 ≤ t)
    (hs : Separated H W w T δ A)
    (hf : ∀ B ∈ A, Reserve H W w T (fine δ) B (C B) (F B) (e B)) :
    (∑ B ∈ A, exp (-(t*e B))) ≤
      envelope r k T t + 4*(k:ℝ)^2*t*δ^2 + k*exp (-(t*δ)) := by
  let U := A.filter fun B => e B ≤ δ
  have hsub : U ⊆ A := filter_subset _ _
  have hU : U.card ≤ k := (card_le_card hsub).trans hn
  have h₁ : (∑ B ∈ U, exp (-(t*e B))) ≤ envelope r k T t + 4*(k:ℝ)^2*t*δ^2 := by
    cases huy : U.card with
    | zero =>
      rw [card_eq_zero.mp huy,sum_empty]
      exact add_nonneg (envelope_nn hr hT hk ht) (by positivity)
    | succ n =>
      let σ : Fin (n+1) ≃ U := (equivFinOfCardEq huy).symm
      let g (i : Fin (n+1)) := (σ i).val
      have hg (i) : g i ∈ A := hsub (σ i).property
      have hi : Injective g := fun _ _ he => σ.injective (Subtype.ext he)
      have he : (∑ i, exp (-(t*e (g i)))) = ∑ B ∈ U, exp (-(t*e B)) :=
        (σ.sum_comp (fun B => exp (-(t*e B.val)))).trans (sum_attach U (fun B => exp (-(t*e B))))
      rw [←he]
      rw [huy] at hU
      exact panel_exchange (g:=g) (f:=C ∘ g) (J:=F ∘ g) (e:=e ∘ g)
        hw hr hH hc hT hd hd' hδ hU ht (fun i => hf _ (hg i))
        (fun i => (mem_filter.mp (σ i).property).2)
        (fun i => (hs.1 _ (hg i)).choose_spec.1.2.1)
        (fun i j hij => hs.2 _ (hg i) _ (hg j) (hi.ne hij))
  have h₂ : (∑ B ∈ A \ U, exp (-(t*e B))) ≤ k*exp (-(t*δ)) := by
    have hx : ((A \ U).card:ℝ) ≤ k := by
      exact_mod_cast (card_le_card sdiff_subset).trans hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro B hB
    obtain ⟨hB,hu⟩ := mem_sdiff.mp hB
    have hb := le_of_not_ge (show ¬ e B ≤ δ from fun h => hu (mem_filter.mpr ⟨hB,h⟩))
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hb ht))
  rw [←sum_sdiff hsub,add_comm]
  exact add_le_add h₁ h₂

end
end Flagship.Containers.Routing.Precision.Spectrum
