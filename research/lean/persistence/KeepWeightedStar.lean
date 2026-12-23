import KeepExactTail

/-!
# An exact evaluation on stars for unequal probabilities and odds
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem star_formula (hu : u ∉ S) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v) :
    gap (spokes u S) (insert u S) z p w =
      z u * (w u * p u) * tail (fun _ => True) (fun v => z v * p v) S := by
  obtain ⟨hb,hr⟩ := spokes_rank hu
  rw [graph hb (fun E he => (hr E he).le) hz hp hw,fanSum,star_weighted hu]
  simp [tail,mul_ite]

theorem pair_formula (hu : u ∉ S) (z p w : V → ℝ) :
    cubic (spokes u S) (insert u S) z p w =
    z u * (w u * p u) * elementary (fun v => z v * p v) S 2 := by
  rw [leading,layer,star_weighted hu]
  apply congrArg (z u * (w u * p u) * ·)
  rw [elementary,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun R _ => ?_
  by_cases h : R.card = 2 <;> simp [h]

theorem star_attains (hu : u ∈ W) (hn : 3 ≤ W.card) (hz : ∀ v, 0 < z v) (hp : Valid p)
    (hp' : ∀ v, 0 < p v) (hw : ∀ v, 0 < w v) :
    0 < cubic (spokes u (W.erase u)) W z p w ∧
    gap (spokes u (W.erase u)) W z p w / cubic (spokes u (W.erase u)) W z p w =
      leafFactor (fun v => z v * p v) (W.erase u) := by
  have he := pair_formula (notMem_erase u W) z p w
  have hg := star_formula (notMem_erase u W) (fun v => (hz v).le) hp (fun v => (hw v).le)
  rw [insert_erase hu] at he hg
  have ha := mul_pos (hz u) (mul_pos (hw u) (hp' u))
  rw [he,hg,mul_div_mul_left _ _ ha.ne']
  have ht : 2 ≤ (W.erase u).card := by rw [card_erase_of_mem hu]; omega
  exact ⟨mul_pos ha (elementary_pos (fun v => mul_pos (hz v) (hp' v)) ht),rfl⟩

end
end Flagship.Containers.Routing.Persistence
