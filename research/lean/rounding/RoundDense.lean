import RoundExpected
import RoundRawPrice

/-!
# Rounding proportional demands at the original vertex prices
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

/-- The loss depends only on test width. No bound on the sizes of the
targets, prices or fractional budget is required. -/
theorem dense [Fintype V] (hk : 0 < k) (hq : ∀ v, 0 ≤ q v)
    (hb : ∀ S, 0 ≤ b S) (hn : ∀ S ∈ A, S.Nonempty) (hs : ∀ S ∈ A, S.card ≤ k)
    (he : ∀ E ∈ H, E.Nonempty) (hd : ∀ E ∈ H, (E.card:ℝ) - 1/2 ≤ full A b E) :
    ∃ G, Covers G H ∧ price q G ≤ factor k * fractional A b q := by
  let W := (univ : Finset V)
  have hw : ∀ S ∈ A, S ⊆ W := fun _ _ => subset_univ _
  have ha : ∀ S ∈ A, 0 ≤ b S := fun S _ => hb S
  let f := fun X => singletonBill A b q X + (tickets A b q k X + toll A b q k W X)
  obtain ⟨X,_,hm⟩ := below_mean W (draw_valid hk hq) f
  obtain ⟨G,hg,hc⟩ := budget hk hq hb A W X
  refine ⟨_,cover hn ha he (fun _ _ => subset_univ _) hd X G,
    (raw_price hq hg b H W X).trans ((add_le_add (heating hq ha X) hc).trans
      (hm.trans ?_))⟩
  unfold f
  rw [both,both]
  refine (add_le_add (singletons hk hq ha hw)
    (add_le_add (samples hk hq ha hw hs) (remainder hk hq ha hw hs))).trans_eq ?_
  unfold factor
  ring

end
end Flagship.Containers.Routing.Rounding
