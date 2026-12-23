import SoftResults

/-!
# Pair tests and the length-weighted probability inequality
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem light_of_pair (hx : 0 ≤ x) (hd : ∀ P : Finset V, P.card = 2 →
    ∑ E ∈ above H P, x^(E.card-1) ≤ 1) : Light H x := by
  intro S hs
  obtain ⟨P,hp,h⟩ := exists_subset_card_eq hs
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hx _)) (hd P h)
  intro E he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h₁,hp.trans h₂⟩

theorem weighted (hb : Based H W) (hm : 0 < m)
    (hl : Light (beyond (trim H) m) (factor m)) (hq : 0 < q)
    (ha : 256*(m:ℝ)*q ≤ a) (ha' : a ≤ 1) (hh : Heavy q y H) :
    coin W a (okay H) ≤ Real.exp (-(a*y/(4*q))) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le ha' (weighted_price hb hm hl hq ha ha')
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hh _ hg) (by positivity)

end
end Flagship.Containers.Routing.Soft
