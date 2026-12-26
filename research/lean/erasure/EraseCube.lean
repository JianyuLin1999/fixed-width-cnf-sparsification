import EraseAverage

/-!
# Thinning twice and forcing coordinates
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

theorem avg_mul (W : Finset V) (p x : ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => f X * x) = avg W p f * x := by
  simp only [mul_comm _ x,avg_scale]

theorem avg_minus (W : Finset V) (p : ℝ) (f g : Finset V → ℝ) :
    avg W p (fun X => f X - g X) = avg W p f - avg W p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_div (W : Finset V) (p x : ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => f X / x) = avg W p f / x := by
  simp only [div_eq_mul_inv,avg_mul]

theorem avg_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ X ⊆ W, 0 ≤ f X) :
    0 ≤ avg W p f := by
  simpa using avg_le (f:=fun _ => 0) hp hp' hf

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ W, f X ≤ c) :
    avg W p f ≤ c := by
  simpa using avg_le (g:=fun _ => c) hp hp' hfg

theorem avg_below (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ W, c ≤ f X) :
    c ≤ avg W p f := by
  simpa using avg_le (f:=fun _ => c) hp hp' hfg

theorem avg_repeat (W : Finset V) (a b : ℝ) (f : Finset V → ℝ) :
    avg W a (fun X => avg X b f) = avg W (a*b) f := by
  classical
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i W hi ih =>
    have he : (avg W a fun X => avg (insert i X) b f) =
        (1-b)*avg W (a*b) f+b*avg W (a*b) (fun X => f (insert i X)) := by
      rw [←ih f,←ih (fun X => f (insert i X)),←avg_lin]
      exact avg_congr (fun X hx => avg_insert (fun h => hi (hx h)) b f) a
    rw [avg_insert hi,avg_insert hi,he,ih f]
    ring

theorem avg_law (W : Finset V) (t : ℝ) (f : Finset V → ℝ) :
    avg W (chance t) f = law W t f := by
  classical
  induction W using Finset.induction_on generalizing f with
  | empty => simp [law,op]
  | @insert i W hi ih => rw [avg_insert hi,law_insert hi,ih,ih]

theorem avg_pin [DecidableEq V] (hp : p < 1) (hs : S ⊆ W) (f : Finset V → ℝ) :
    avg W p (fun X => if S ⊆ X then f X else 0) =
      p^S.card * avg W p (fun X => f (S ∪ X)) := by
  have hh : chance (-log (1-p)) = p := by
    rw [chance,neg_neg,exp_log (sub_pos.mpr hp)]; ring
  conv => enter [1,2]; rw [←hh]
  rw [avg_law,Sprinkle.pin hs,←avg_law,hh]

end
end Flagship.Containers.Routing.Erasure
