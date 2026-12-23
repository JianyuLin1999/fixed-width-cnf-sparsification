import BlockStart
import BlockBalance

/-!
# Choose the next vertex with largest remaining claim
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

theorem row_method (hp : Valid p) (hq : ∀ v, 0 ≤ q v) (hh : feasible H p q)
    (ha : ready H W A) (hb : ∀ R, 0 ≤ b R) (hg : majorizes A W b f) :
    stage H A W p q b f := by
  induction W using Finset.strongInductionOn generalizing H A b f with
  | _ W ih =>
    intro E he S hs hd x hx hcap
    have hl := sub_nonneg.mpr (hh E he S hs)
    rcases (W ∩ E).eq_empty_or_nonempty with hn|hn
    · rw [closed ha he hn,mass,sum_empty]
      exact add_nonneg (mul_nonneg (rests_nn hp S) (nonnegative hp hg.1))
        (mul_nonneg hl hx)
    obtain ⟨v,hv,hm⟩ := (W ∩ E).exists_max_image (claim A q b) hn
    obtain ⟨hW,hE⟩ := mem_inter.mp hv
    have hs' := disjoint_left.mp hd hW
    refine balance hp hW hs' hl (hcap _ hv) ?_ ?_
    · have h₁ := found_major hg hW
      have hb' : ∀ R, 0 ≤ addBack v b R := fun R => hb _
      have hh' : feasible (remaining H v) p q :=
        fun J hJ => hh J (mem_filter.mp hJ).1
      exact start hp hq hb' (on_success ha v) h₁
        (ih (W.erase v) (erase_ssubset hW) hh' (on_success ha v) hb' h₁)
    have hd' : Disjoint (W.erase v) (insert v S) := by
      rw [disjoint_insert_right]
      exact ⟨notMem_erase v W,hd.mono_left (erase_subset ..)⟩
    refine ih (W.erase v) (erase_ssubset hW) hh (on_miss ha v) hb (miss_major hg v)
      _ he _ (insert_subset hE hs) hd' _ (claim_nn hq hb A v) ?_
    intro u hu
    obtain ⟨hu,hE'⟩ := mem_inter.mp hu
    exact (fewer hq hb (show remaining A v ⊆ A from filter_subset _ _) u).trans
      (hm u (mem_inter.mpr ⟨(mem_erase.mp hu).2,hE'⟩))

/-- A product-weight lower bound for the expected payoff of a sample.
It suffices that the payoff dominates each available minimal transversal. -/
theorem domination (hp : Valid p) (hq : ∀ v, 0 ≤ q v) (hh : feasible H p q)
    (ha : ready H W A) (hb : ∀ R, 0 ≤ b R) (hg : majorizes A W b f) :
    mass A q b ≤ mean W p f :=
  start hp hq hb ha hg (row_method hp hq hh ha hb hg)

end
end Flagship.Containers.Routing.Transversal
