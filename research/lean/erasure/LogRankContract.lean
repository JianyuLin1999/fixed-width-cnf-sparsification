import LogRankMaps

/-!
# Exact thinning factor in the entropy comparison
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem bit_rate (hp : 0 < p) (hp' : p < 1) (hb : 0 < β) (hb' : β < 1)
    (hx : 0 < x) (hy : 0 < y) :
    (1-p)*exp (β⁻¹*log x) + p*exp ((1-β)*(β⁻¹*log x)+β*(β⁻¹*log y)) ≤
      exp (β⁻¹*log ((1-p*β)*x+p*β*y)) := by
  have hv : 0 < 1-p+p*y/x := by
    have hn := sub_pos.mpr hp'
    positivity
  have hs := log_mix hb.le hb'.le one_pos hv
  rw [log_one,mul_zero,zero_add] at hs
  have he : (1-p*β)*x+p*β*y = x*((1-β)*1+β*(1-p+p*y/x)) := by field_simp; ring
  have ht : (1-β)*(β⁻¹*log x)+β*(β⁻¹*log y) =
      β⁻¹*log x+log y-log x := by field_simp; ring
  rw [ht,exp_sub,exp_add,exp_log hx,exp_log hy,he,log_mul hx.ne'
    (mix_pos hb.le hb'.le one_pos hv).ne',mul_add,exp_add]
  have h₁ : 1-p+p*y/x ≤ exp (β⁻¹*log ((1-β)*1+β*(1-p+p*y/x))) :=
    (log_le_iff_le_exp hv).mp ((le_inv_mul_iff₀ hb).mpr hs)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  ring

theorem tensor_rate (hp : 0 < p) (hp' : p < 1) (hb : 0 < β) (hb' : β < 1)
    (W : Finset V) (l : Finset V → ℝ) :
    avg W p (fun X => exp (β⁻¹*avg X β l)) ≤
      exp (β⁻¹*log (avg W (p*β) (fun X => exp (l X)))) := by
  classical
  have ha := (mul_rate hp hb').trans hp'
  have h₀ := mul_pos hp hb
  induction W using Finset.induction_on generalizing l with
  | empty => simp
  | @insert i W hi ih =>
    rw [avg_insert hi,avg_insert hi]
    refine le_trans ?_ (bit_rate hp hp' hb hb'
      (avg_pos h₀ ha (fun _ _ => exp_pos _)) (avg_pos h₀ ha (fun _ _ => exp_pos _)))
    refine add_le_add (mul_le_mul_of_nonneg_left (ih l) (by linarith))
      (mul_le_mul_of_nonneg_left ?_ hp.le)
    let l' := fun X => l (insert i X)
    refine le_trans ?_ (exp_holder (f:=fun X => β⁻¹ * avg X β l)
      (g:=fun X => β⁻¹ * avg X β l') hp.le hp'.le hb.le hb'.le (ih l) (ih l'))
    refine le_of_eq (avg_congr (fun X hx => ?_) _)
    rw [avg_insert (show i ∉ X from fun h => hi (hx h))]
    unfold l'
    congr 1
    ring

theorem ent_rate [DecidableEq V] (hf : Density W p f) (hb : 0 < β) (hb' : β < 1) :
    ent W (p*β) (proj W p β f) ≤ β*ent W p f := by
  refine dual_bound (hf.proj hb hb') (fun l => ?_)
  rw [proj_ex hf hb']
  have hu := dual_le hf (fun X => β⁻¹ * avg X β l)
  rw [ex_scale] at hu
  have he := log_le_log
    (avg_pos hf.pos hf.small (f:=fun X => exp (β⁻¹*avg X β l)) (fun _ _ => exp_pos _))
    (tensor_rate hf.pos hf.small hb hb' W l)
  rw [log_exp] at he
  have hl := mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl he)) hb.le
  rwa [mul_add,mul_inv_cancel_left₀ hb.ne',mul_inv_cancel_left₀ hb.ne'] at hl

end
end Flagship.Containers.Routing.Erasure
