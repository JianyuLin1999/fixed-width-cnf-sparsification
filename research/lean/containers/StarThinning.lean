import DeletionPrice

/-!
# Two stages of product sampling and an arbitrary marked set
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


omit [DecidableEq V] in
theorem law_congr {f g : Finset V → ℝ} (h : ∀ X ⊆ W, f X = g X) (a : ℝ) :
    law W a f = law W a g := by
  unfold law op
  congr 1
  exact sum_congr rfl fun X hx => by rw [h X (mem_powerset.mp hx)]

omit [DecidableEq V] in
theorem law_pair (W : Finset V) (a x y : ℝ) (f g : Finset V → ℝ) :
    law W a (fun X => x*f X + y*g X) = x * law W a f + y * law W a g := by
  unfold law op
  rw [mul_div_assoc',mul_div_assoc',←add_div,mul_sum,mul_sum,←sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem law_thin (h : chance u = chance a * chance b) (W : Finset V) (f : Finset V → ℝ) :
    law W a (fun X => law X b f) = law W u f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [law,op]
  | @insert v W hv ih =>
    have hg : (law W a fun X => law (insert v X) b f) =
        (1-chance b)*law W u f + chance b*law W u (fun X => f (insert v X)) := by
      rw [←ih f,←ih (fun X => f (insert v X)),←law_pair]
      exact law_congr (fun X hx => law_insert (fun hh => hv (hx hh)) b f) a
    rw [law_insert hv,law_insert hv,h,hg,ih f]
    ring

def absent (D X : Finset V) : ℝ := if Disjoint D X then 1 else 0

theorem absent_law (hd : D ⊆ W) (a : ℝ) :
    law W a (absent D) = Real.exp (D.card*(-a)) := by
  induction D using Finset.induction_on generalizing W with
  | empty =>
    unfold absent
    simp only [disjoint_empty_left,if_true,law_const,card_empty,Nat.cast_zero,
      zero_mul,Real.exp_zero]
  | @insert v D hv ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hd
    have hs : D ⊆ W.erase v :=
      fun x hx => mem_erase.mpr ⟨by intro h; exact hv (h ▸ hx),h₂ hx⟩
    have hh : law (W.erase v) a (absent (insert v D)) =
        law (W.erase v) a (absent D) := by
      refine law_congr (fun X hx => ?_) a
      have hn : v ∉ X := fun h => notMem_erase v W (hx h)
      simp [absent,disjoint_insert_left,hn]
    have he : (fun X => absent (insert v D) (insert v X)) = fun _ => 0 := by
      funext X; simp [absent,disjoint_insert_left]
    conv_lhs => rw [←insert_erase h₁,law_insert (notMem_erase v W),hh,ih hs,he]
    rw [law_const,mul_zero,add_zero,card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,
      chance,sub_sub_cancel,←Real.exp_add]
    congr 1
    ring



end
end Flagship.Containers.Routing
