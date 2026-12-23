import BlockLoads
import BlockSequence

/-!
# An improved bound whenever a small set must be hit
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

namespace Stability

namespace Family
variable (T : Family V k)

theorem short (he : T.required E) :
    scalar E.card * T.total ≤ scalar k * T.value := by
  induction E using Finset.strongInductionOn generalizing T with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|hn
    · have h := mul_nonneg (nn k) (T.total_nn.trans T.sound)
      simpa [scalar,activity] using h
    obtain ⟨v,hv,hmax⟩ := T.largest he hn
    have hv' := he.1 hv
    have hs := ih (E.erase v) (erase_ssubset hv) (T.no hv') (T.reduced he hv')
    have hh := mul_le_mul_of_nonneg_left (T.yes hv').sound (nn k)
    rw [T.cost_yes hv'] at hh
    have hx : E.card = (E.erase v).card + 1 := (card_erase_add_one hv).symm
    rw [hx,Nat.cast_succ] at hmax
    rw [hx]
    have hd : (T.no hv').total = T.total - T.load v := eq_sub_of_add_eq (T.cost_no hv')
    rw [hd] at hs
    linarith only [compare_step _ hmax,hs,hh,congrArg (scalar k * ·) (T.value_split hv')]

theorem short_at (he : T.required E) (hc : E.card ≤ n) :
    scalar n * T.total ≤ scalar k * T.value := by
  rcases E.eq_empty_or_nonempty with rfl|hn
  · have ha : T.sets = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun R hr => he.2 R hr (disjoint_empty_left _)
    have h := mul_nonneg (nn k) (T.total_nn.trans T.sound)
    simpa [total,mass,ha] using h
  exact (mul_le_mul_of_nonneg_right (smaller (card_pos.mpr hn) hc) T.total_nn).trans
    (T.short he)

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
