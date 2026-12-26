import VaryGibbs

/-!
# Normalized densities and their logarithms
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

def unitize (W : Finset V) (p : ℝ) (g : Finset V → ℝ) (X : Finset V) :=
  g X / avg W p g

theorem normal (hp : 0 < p) (hp' : p < 1) (hg : ∀ X ⊆ W, 0 ≤ g X)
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

theorem dual_bound (hf : Density W p f)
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

end
end Flagship.Containers.Routing.Erasure
