import BoxAssembly

/-!
# Fresh product law along each new column, with no independence assumption between columns
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


theorem rows_law (t : State) :
    (prior J (U × V) t).Carries byRows ((prior J U t).iid (Grid J V)) := by
  apply Law.reshape (e:=fun v u => gridPair u v)
  intro a b h
  exact Prod.ext (congrArg right h) (congrArg left h)

theorem row_law (t : State) (v : Grid J V) :
    (prior J (U × V) t).Carries (fun x => byRows x v) (prior J U t) :=
  (rows_law t).comp (Law.one (fun _ => prior J U t) v)

namespace Stage
variable (M : Stage J U X) (N : Stage J V Y) {t z w : State}

theorem independent (h : M.Runs t z c) (u : Grid J U) (g : Picture J V → ℝ) :
    (prior J (U × V) t).E (fun x => (M.law.iid (Grid J V)).E
      (fun r => g (M.col x r u))) = (prior J V z).E g := by
  let F := fun (a : Grid J V → Picture J U × X) => fun v => M.out (a v).1 (a v).2 u
  have he : (((prior J U t).prod M.law).iid (Grid J V)).Carries F (prior J V z) := by
    apply Law.carries_prod
    intro f
    unfold F Law.iid
    rw [Law.factors _ (fun i (p : Picture J U × X) => f i (M.out p.1 p.2 u))]
    apply prod_congr rfl
    intro v _
    rw [Law.pair]
    exact h.1 u (f v)
  rw [←he g,←Law.zip _ _ (fun a => g (F a))]
  exact rows_law t (fun a => (M.law.iid (Grid J V)).E (fun r =>
    g (fun v => M.out (a v) (r v) u)))

theorem next_cell (h : M.Runs t z c) (h' : N.Runs z w p)
    (v : Grid J (U × V)) (f : Color → ℝ) :
    (prior J (U × V) t).E (fun x => (M.chain N).law.E fun r => f ((M.chain N).out x r v))
      = w.colors.E f := by
  refine Eq.trans ?_ (h'.1 (right v) f)
  rw [←M.independent h (left v) (fun a => N.law.E (fun s => f (N.out a s (right v))))]
  refine Law.eq _ fun x => ?_
  rw [show (M.chain N).law = (M.law.iid _).prod (N.law.iid _) from rfl,Law.pair]
  refine Law.eq _ fun r => ?_
  simp only [M.chain_out]
  exact Law.one (fun _ => N.law) (left v)
    (fun s => f (N.out (M.col x r (left v)) s (right v)))

end Stage

end
end Typical.Boxes
