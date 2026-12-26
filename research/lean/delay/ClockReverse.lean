import ClockStationary

/-!
# Reverse thinning for the selected law at varying rates
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

section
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
    ∀ l : Finset V → ℝ,
    ex W p f (fun X => exp (2 * avg X eighth l)) ≤
      (ex W p f (fun X => avg X eighth (fun Y => exp (l Y))))^2 := by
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

/-- Express a density at one fixed reference rate to reuse reverse thinning. -/
def rebase (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  cell W p X * f X / Erasure.cell W (1/2) X

theorem rebase_ex (W : Finset V) (p : V → ℝ) (f h : Finset V → ℝ) :
    Erasure.ex W (1/2) (rebase W p f) h = ex W p f h := by
  refine sum_congr rfl fun X _ => ?_
  have hc := Erasure.cell_pos (by norm_num : (0:ℝ) < 1/2) (by norm_num) W X
  change Erasure.cell W (1/2) X * (rebase W p f X * h X) = cell W p X * (f X * h X)
  rw [rebase,←mul_assoc, mul_div_cancel₀ _ hc.ne',mul_assoc]

theorem Density.rebase (hf : Density W p f) : Erasure.Density W (1/2) (Vertex.rebase W p f) := by
  refine ⟨by norm_num,by norm_num,fun X hx => ?_,?_⟩
  · exact div_nonneg (mul_nonneg (cell_nn hf.pos.le hf.small.le _ _) (hf.nn _ hx))
      (Erasure.cell_pos (by norm_num : (0:ℝ) < 1/2) (by norm_num) _ _).le
  have he := rebase_ex W p f (fun _ => 1)
  rw [hf.const,Erasure.ex] at he
  simpa only [mul_one] using he

abbrev reduced : V → ℝ := ray (Erasure.retain (1/8))

theorem Chosen.transfer [DecidableEq V] (ht : Chosen W P p K f)
    (hh : Erasure.Decreases W h) (hg : ∀ X ⊆ W, 0 < f X → 0 ≤ g X ∧ g X ≤ 1) :
    (ex W p f g)^2 * ex W p f h ≤ ex W p f (fun X => g X * avg X reduced h) := by
  have hc : Erasure.Contract W (1/2) (rebase W p f) (1/8) := by
    intro l
    simp only [rebase_ex]
    simpa only [eighth,avg_ray] using ht.contract l
  have hm : ∀ X ⊆ W, 0 < rebase W p f X → 0 ≤ g X ∧ g X ≤ 1 :=
    fun X hx hp => hg X hx (by
      have hc := Erasure.cell_pos (by norm_num : (0:ℝ) < 1/2) (by norm_num) W X
      rw [rebase,lt_div_iff₀ hc,zero_mul] at hp
      exact pos_of_mul_pos_right hp (cell_nn ht.prob.pos.le ht.prob.small.le W X))
  simpa only [reduced,avg_ray,rebase_ex] using
    Erasure.transfer ht.prob.rebase (by norm_num) (by norm_num) hc hh hm

end
end Flagship.Containers.Routing.Vertex
