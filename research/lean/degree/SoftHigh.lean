import SoftFast

/-!
# High differential rates bound the sum of the edge prices
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

theorem add_bills {J : Type} (hq : 0 ≤ q) (I : Finset J) (f : J → Graph V)
    (hs : H ⊆ I.biUnion f) : bill q H ≤ ∑ j ∈ I, bill q (f j) := by
  refine le_trans (b:=bill q (I.biUnion f)) ?_ ?_
  · rw [bill_sum,bill_sum]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  clear hs
  induction I using Finset.induction_on with
  | empty => simp [bill_none]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (subadd (fun _ => hq) _ _).trans (add_le_add le_rfl ih)

theorem two_prices (ht : Twin H) (hq : 0 < q) (hu : q ≤ 1)
    (hx : ∀ T ∈ C, 2 ≤ T.card) (hc : Covers C H) :
    bill q H ≤ 2 * bill q C := by
  have hs : H ⊆ C.biUnion (above H) := by
    intro E he
    obtain ⟨S,hs,h⟩ := hc.1 E he
    exact mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨he,h⟩⟩
  refine (add_bills hq.le C _ hs).trans ?_
  rw [bill_sum,mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [bill_sum]
  refine (sum_le_sum (g:=fun _ => q^S.card) (fun E he =>
    pow_le_pow_of_le_one hq.le hu (card_le_card (mem_filter.mp he).2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.small (hx S hs)) (by positivity)

theorem high (hb : Based H W) (ht : Twin H) (hq : 0 < q) (hu : q ≤ 1)
    (ha : 0 < a) (hc : 1 < c) (hp : Pass H W q a c) : c*bill q H ≤ 2*q*W.card := by
  have hc' : 0 < c := by linarith
  let D := W.filter (fun v => c*fee q H {v} ≤ q)
  let f := fun v => through H {v}
  have hs : H ⊆ D.biUnion f := by
    intro E he
    obtain ⟨v,hv,hh⟩ := cheap_vertex hb ht he hq ha hc' hp
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨(hb E he).2 hv,hh⟩,
      mem_filter.mpr ⟨he,singleton_subset_iff.mpr hv⟩⟩
  refine (mul_le_mul_of_nonneg_left (add_bills hq.le D _ hs) hc'.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g:=fun _ => 2*q) ?_).trans ?_
  · intro v hv
    have hv' : c*fee q H {v} ≤ q := (mem_filter.mp hv).2
    obtain ⟨G,hg,he,_⟩ := Half.optimal (Traces.based hb {v}) q
    have h := two_prices (ht.sub (filter_subset ..)) hq hu (large_tests hq hc hv' hg he) hg
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left h hc'.le).trans
      ((mul_left_comm c _ _).le.trans (mul_le_mul_of_nonneg_left hv' (by norm_num)))
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset ..))) (by positivity)

end
end Flagship.Containers.Routing.Soft.Families
