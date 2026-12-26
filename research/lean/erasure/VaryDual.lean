import VaryComparison
import EraseTransfer

/-!
# The selected law satisfies the dual contraction inequality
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

def mult (f l : Finset V → ℝ) (X : Finset V) := f X * exp (l X)

theorem mult_normal (hf : Density W p f) (l : Finset V → ℝ) :
    Density W p (unitize W p (mult f l)) ∧ Supports W f (unitize W p (mult f l)) := by
  have hx : 0 < avg W p (mult f l) :=
    hf.positive (g:=fun X => exp (l X)) (fun _ _ _ => exp_pos _)
  refine ⟨normal hf.pos hf.small (fun X hX => mul_nonneg (hf.nn _ hX) (exp_pos _).le) hx,?_⟩
  intro X hX h
  exact pos_of_mul_pos_left ((normal_pos hx).mp h) (exp_pos _).le

theorem mult_log (hg : Density W p g) (hs : Supports W f g) (l : Finset V → ℝ) :
    ex W p g (fun X => log (mult f l X)) = ex W p g (fun X => log (f X)) + ex W p g l := by
  rw [←ex_plus]
  refine ex_congr (fun X hx hm => ?_) hg
  rw [mult,log_mul (hs _ hx hm).ne' (exp_pos _).ne',log_exp]

theorem cost_dual (hg : Density W p g) (hf : Density W p f) (hs : Supports W f g)
    (l : Finset V → ℝ) :
    ex W p g l - log (ex W p f (fun X => exp (l X))) ≤ cost W p g f := by
  have he := tilt_le hg (g:=mult f l)
    (fun _ hx hm => mul_pos (hs _ hx hm) (exp_pos _))
    (fun X hx => mul_nonneg (hf.nn _ hx) (exp_pos _).le)
    (hf.positive (g:=fun X => exp (l X)) (fun _ _ _ => exp_pos _))
  rw [mult_log hg hs] at he
  change _ + _ ≤ _ + log (ex W p f (fun X => exp (l X))) at he
  unfold cost
  linarith

theorem cost_exact (hf : Density W p f) (l : Finset V → ℝ) :
    cost W p (unitize W p (mult f l)) f =
      ex W p (unitize W p (mult f l)) l - log (ex W p f (fun X => exp (l X))) := by
  obtain ⟨hg,hs⟩ := mult_normal hf l
  have hh := normal_log hg (g:=mult f l)
    (fun _ hx hm => mul_pos (hs _ hx hm) (exp_pos _))
    (hf.positive (g:=fun X => exp (l X)) (fun _ _ _ => exp_pos _))
  rw [mult_log hg hs] at hh
  unfold cost ent
  rw [hh]
  unfold ex mult
  ring

theorem Chosen.contract [DecidableEq V] (ht : Chosen W P p K f) :
    Contract W p f eighth := by
  intro l
  let h := fun X => 2*avg X eighth l
  let g := unitize W p (mult f h)
  obtain ⟨hg,hs⟩ := mult_normal ht.prob h
  have hu : Trial W P p K g :=
    ⟨ht.times,ht.ideal,hg,fun _ hx hm => ht.inside _ hx (hs _ hx hm)⟩
  have he := cost_dual (hg.proj e_pos e_lt) (ht.prob.proj e_pos e_lt)
    (ht.carries Subset.rfl hu) l
  have hh := ht.contract_cost hg hs
  rw [cost_exact ht.prob] at hh
  rw [proj_ex hg e_lt,proj_ex ht.prob e_lt] at he
  have hl := ht.prob.positive (g:=fun X => exp (h X)) (fun _ _ _ => exp_pos _)
  have hr := ht.prob.positive (g:=fun X => avg X eighth (fun Y => exp (l Y)))
    (fun _ _ _ => avg_pos e_pos e_lt (fun _ _ => exp_pos _))
  rw [←log_le_log_iff hl (pow_pos hr 2),log_pow,Nat.cast_ofNat]
  unfold h at hh hl
  rw [ex_scale] at hh
  unfold h at he
  linarith

end
end Flagship.Containers.Routing.Erasure
