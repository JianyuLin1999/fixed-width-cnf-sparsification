import ClockAverages

/-!
# Entropy variational inequalities for unequal rates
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
def ent (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) :=
  ex W p f (fun X => log (f X))

def Supports (W : Finset V) (g f : Finset V → ℝ) :=
  ∀ X ⊆ W, 0 < f X → 0 < g X

theorem avg_strict (hp : 0 ≺ p) (hp' : p ≺ 1) (hfg : ∀ Y ⊆ W, f Y ≤ g Y)
    (hx : X ⊆ W) (ht : f X < g X) : avg W p f < avg W p g :=
  sum_lt_sum (fun Y hy => mul_le_mul_of_nonneg_left (hfg Y (mem_powerset.mp hy))
    (cell_pos hp hp' _ _).le) ⟨X,mem_powerset.mpr hx,
      mul_lt_mul_of_pos_left ht (cell_pos hp hp' _ _)⟩

theorem gibbs_point (hf : Density W p f) (hg : Density W p g) (hs : Supports W g f)
    (X : Finset V) (hx : X ⊆ W) :
    f X * (log (g X)-log (f X)) ≤ g X-f X := by
  by_cases he : f X = g X
  · simp [he]
  exact (Erasure.log_tangent_strict (hf.nn X hx) (hg.nn X hx) (hs _ hx) he).le

theorem gibbs (hf : Density W p f) (hg : Density W p g) (hs : Supports W g f) :
    ex W p f (fun X => log (g X)) ≤ ent W p f := by
  have hh := avg_le hf.pos.le hf.small.le (gibbs_point hf hg hs)
  rw [avg_minus,hg.one,hf.one,sub_self] at hh
  exact sub_nonpos.mp ((ex_minus _ _ _ _ _).symm.le.trans hh)

theorem gibbs_eq (hf : Density W p f) (hg : Density W p g) (hs : Supports W g f)
    (he : ent W p f ≤ ex W p f (fun X => log (g X))) :
    ∀ X ⊆ W, f X = g X := by
  intro X hx
  by_contra hn
  have hh := avg_strict hf.pos hf.small (gibbs_point hf hg hs) hx
    (Erasure.log_tangent_strict (hf.nn X hx) (hg.nn X hx) (hs _ hx) hn)
  rw [avg_minus,hg.one,hf.one,sub_self] at hh
  exact (not_lt_of_ge he) (sub_neg.mp ((ex_minus _ _ _ _ _).symm.le.trans_lt hh))

theorem ent_nn (hf : Density W p f) : 0 ≤ ent W p f := by
  have hg : Density W p (fun _ => 1) :=
    ⟨hf.pos,hf.small,fun _ _ => zero_le_one,avg_const _ _ _⟩
  simpa only [log_one,hf.const] using gibbs hf hg (fun _ _ _ => one_pos)

def unitize (W : Finset V) (p : V → ℝ) (g : Finset V → ℝ) (X : Finset V) :=
  g X / avg W p g

theorem normal (hp : 0 ≺ p) (hp' : p ≺ 1) (hg : ∀ X ⊆ W, 0 ≤ g X)
    (hm : 0 < avg W p g) : Density W p (unitize W p g) := by
  refine ⟨hp,hp',fun X hx => div_nonneg (hg X hx) hm.le,?_⟩
  unfold unitize
  rw [avg_div,div_self hm.ne']

theorem normal_log (hf : Density W p f) (hg : Supports W g f)
    (hm : 0 < avg W p g) :
    ex W p f (fun X => log (unitize W p g X)) =
      ex W p f (fun X => log (g X)) - log (avg W p g) := by
  have he := ex_congr (g:=fun X => log (unitize W p g X))
    (h:=fun X => log (g X)-log (avg W p g))
    (fun X hx hh => log_div (hg X hx hh).ne' hm.ne') hf
  rwa [ex_minus,hf.const] at he

theorem normal_pos (hm : 0 < avg W p g) : 0 < unitize W p g X ↔ 0 < g X := by
  rw [unitize,lt_div_iff₀ hm,zero_mul]

theorem tilt_le (hf : Density W p f) (hg : Supports W g f)
    (hn : ∀ X ⊆ W, 0 ≤ g X) (hm : 0 < avg W p g) :
    ex W p f (fun X => log (g X)) ≤ ent W p f + log (avg W p g) := by
  have hh := gibbs hf (normal hf.pos hf.small hn hm)
    (fun X hx hX => (normal_pos hm).mpr (hg _ hx hX))
  rw [normal_log hf hg hm] at hh
  linarith

theorem dual_le (hf : Density W p f) (l : Finset V → ℝ) :
    ex W p f l ≤ ent W p f + log (avg W p (fun X => exp (l X))) := by
  have hn : ∀ X ⊆ W, 0 < exp (l X) := fun _ _ => exp_pos _
  simpa only [log_exp] using tilt_le hf (g:=fun X => exp (l X)) (fun _ _ _ => exp_pos _)
    (fun X hx => (hn _ hx).le) (avg_pos hf.pos hf.small hn)

theorem dual_bound {c : ℝ} (hf : Density W p f)
    (ha : ∀ l, ex W p f l ≤ c + log (avg W p (fun X => exp (l X)))) :
    ent W p f ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hn (X : Finset V) (hx : X ⊆ W) : 0 < f X + ε := add_pos_of_nonneg_of_pos (hf.nn _ hx) hε
  have hh := ha (fun X => log (f X + ε))
  rw [avg_congr (W:=W) (f:=fun X => exp (log (f X + ε))) (g:=fun X => f X + ε)
    (fun X hx => exp_log (hn X hx)) p,avg_plus,hf.one,avg_const] at hh
  refine (hf.le (g:=fun X => log (f X)) (h:=fun X => log (f X + ε))
    (fun X _ hX => log_le_log hX (by linarith))).trans ?_
  linarith [log_le_sub_one_of_pos (show 0 < 1+ε by linarith)]

theorem exp_holder {a b β : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hf : avg W p (fun Y => exp (f Y)) ≤ exp a)
    (hg : avg W p (fun Y => exp (g Y)) ≤ exp b) :
    avg W p (fun Y => exp ((1-β)*f Y+β*g Y)) ≤ exp ((1-β)*a+β*b) := by
  have h₁ : avg W p (fun Y => exp (f Y-a)) ≤ 1 := by
    simp only [exp_sub,avg_div,div_le_one (exp_pos _)]
    exact hf
  have h₂ : avg W p (fun Y => exp (g Y-b)) ≤ 1 := by
    simp only [exp_sub,avg_div,div_le_one (exp_pos _)]
    exact hg
  have hx := avg_le (W:=W) (f:=fun Y => exp ((1-β)*(f Y-a)+β*(g Y-b)))
    (g:=fun Y => (1-β)*exp (f Y-a)+β*exp (g Y-b)) hp hp' (fun Y _ =>
      Erasure.exp_mix hb hb' (f Y-a) (g Y-b))
  rw [avg_lin] at hx
  have hz : avg W p (fun Y => exp ((1-β)*(f Y-a)+β*(g Y-b))) ≤ 1 :=
    hx.trans (by nlinarith)
  have he : ∀ Y, (1-β)*(f Y-a)+β*(g Y-b) = ((1-β)*f Y+β*g Y)-((1-β)*a+β*b) :=
    fun _ => by ring
  simp only [he,exp_sub,avg_div,div_le_one (exp_pos _)] at hz
  exact hz

end
end Flagship.Containers.Routing.Vertex
