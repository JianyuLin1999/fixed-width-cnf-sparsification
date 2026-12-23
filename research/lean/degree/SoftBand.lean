import SoftIncident
import SoftFactor

/-!
# One pointwise test for the whole intensity interval
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem band_price (hb : Based H W) (ht : PairCap H) (hg : Band H j)
    (hq : 0 < q) (ha : 96*q ≤ a) (hu : a ≤ 1) (hw : a ≤ w)
    (he : E ∈ H) (hs : S ⊆ E) (hn : S.Nonempty) :
    kernel H q w S ≤ (1+overhead j)*(q*S.card) := by
  have hp : 0 < a := by linarith
  have hS : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  refine (incident_sum hb hq (hp.trans_le hw) S).trans ?_
  rw [add_mul,one_mul,mul_comm q (S.card:ℝ)]
  refine add_le_add le_rfl (le_of_mul_le_mul_left ?_ hS)
  rw [mul_sum]
  refine (sum_le_sum (g:=fun _ => q*(overhead j/2)) ?_).trans ?_
  · intro F hf
    have hn := (hb F (mem_filter.mp hf).1).1
    obtain ⟨h₁,h₂⟩ := hg.inside he hs hf
    exact (mul_le_mul_of_nonneg_left (one_view hq.le hp hu hw hn) hS.le).trans
      (fraction_factor h₁ (card_pos.mpr hn) h₂ hq ha)
  rw [sum_const,nsmul_eq_mul]
  have hc : ((neighborsOf H S).card:ℝ) ≤ 2*S.card^2 := by exact_mod_cast ht.count S
  have := positive_error j
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ q*(overhead j/2) by positivity)).trans_eq
    (by ring)

theorem Band.pass (hg : Band H j) (hb : Based H W) (ht : PairCap H)
    (hq : 0 < q) (ha : 96*q ≤ a) (hu : a ≤ 1) :
    Pass H W q a (1/(1+overhead j)) := by
  intro Z _
  rcases (core H Z).eq_empty_or_nonempty with h|h
  · simp [h,kernel]
  obtain ⟨E,he,hs⟩ := under_edge h
  have hw : a ≤ odds a := by unfold odds; linarith [Real.add_one_le_exp a]
  have := positive_error j
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact band_price hb ht hg hq ha hu hw he hs h

end
end Flagship.Containers.Routing.Soft.Families
