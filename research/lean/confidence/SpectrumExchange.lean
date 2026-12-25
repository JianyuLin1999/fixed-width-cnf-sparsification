import SpectrumFine

/-!
# Converting a list of reserve covers to a feasible panel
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

theorem panel_exchange {f g : Fin (n+1) → Finset V} {J : Fin (n+1) → Graph V}
    {e : Fin (n+1) → ℝ} (hw : ∀ v, 0 < w v) (hr : 1 ≤ r)
    (hH : ranked H W r) (hc : Costly H w T) (hT : 0 ≤ T)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hδ : (k:ℝ)*(4*δ^2)+δ ≤ 1)
    (hn : n+1 ≤ k) (ht : 0 ≤ t)
    (hf : ∀ i, Reserve H W w T (fine δ) (g i) (f i) (J i) (e i))
    (he : ∀ i, e i ≤ δ) (hm : ∀ i, T-δ ≤ mass w (g i))
    (hs : ∀ i j, i ≠ j → 1/2-2*δ ≤ mass w (g i \ g j)) :
    (∑ i, exp (-(t*e i))) ≤ envelope r k T t + 4*(k:ℝ)^2*t*δ^2 := by
  let R := ∑ i, Fragments.price w (J i)
  have hR : 0 ≤ R := sum_nonneg fun _ _ => nn hw _
  have hb := fine_big hd hd'
  have hp : R ≤ (k:ℝ)*(4*δ^2) := total_bill hw hc hd hd' hn hf he
  obtain ⟨K,hK,hu,hf'⟩ := common_graph hw hH hc (fun i => (hf i).hits)
  have hgap := reserve_gap hw hb hf hm he hs hd'
  have hq := fill_panel hw hK hr hu hf' hgap
    (fun i => ((hf i).limit hw hb).trans (by linarith [he i])) hR hT hd.le (by linarith)
  let u := addCommon (table f w) R
  have hi (i : Fin (n+1)) :
      exp (-(t*e i)) ≤ exp (-(t*((∑ D ∈ column i, u D)-T))) + t*R := by
    apply lose ht ((hf i).nonneg hw hc hb) hR
    unfold u
    rw [common_column,column_sum]
    have h₁ := (hf i).limit hw hb
    unfold mass at h₁
    linarith
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine add_le_add (hq.score_le (by omega) hn ht) ?_
  have hk : ((n+1:ℕ):ℝ) ≤ k := by exact_mod_cast hn
  exact (mul_le_mul hk (mul_le_mul_of_nonneg_left hp ht)
    (by positivity) (by positivity)).trans_eq (by ring)

end
end Flagship.Containers.Routing.Precision.Spectrum
