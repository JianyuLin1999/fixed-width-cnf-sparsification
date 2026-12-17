import AxisDegree

/-!
# The full edge list is an optimal cover for suitable dimensions
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


theorem paid (hk : 3 ≤ Fintype.card B) (hr : 2*(Fintype.card B-1) = r)
    (hq : 0 < q) (hq' : q ≤ 1/2) (hi : (2*Fintype.card I : ℝ)*q^r = q)
    (hn : S.Nonempty) (hs : S.card ≤ r) :
    ((above S).card:ℝ) * q^r ≤ q^S.card := by
  have h1 : q ≤ 1 := by linarith
  rcases lt_or_eq_of_le (show 1 ≤ S.card from card_pos.mpr hn) with h|h
  · rcases lt_or_eq_of_le (show 2 ≤ S.card from h) with h'|h'
    · have he : ((above S).card:ℝ) ≤ 1 := by exact_mod_cast on_three h'
      exact (mul_le_of_le_one_left (by positivity) he).trans (pow_le_pow_of_le_one hq.le h1 hs)
    · have he : ((above S).card:ℝ) ≤ 2 := by exact_mod_cast on_pair h
      have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ q^r by positivity)
      have h2 := pow_le_pow_of_le_one hq.le h1 (show 2+1 ≤ r by omega)
      rw [pow_succ] at h2
      rw [←h']
      exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hq' (sq_nonneg q)])
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h.symm
    rw [on_point hk,card_singleton,pow_one]
    push_cast
    exact hi.le

theorem weigh (hr : 2*(Fintype.card B-1) = r) (hA : A ⊆ family I B) (q : ℝ) :
    bill q A = A.card * q^r := by
  rw [bill_sum,sum_congr rfl (fun E he => congrArg (q^·) ((uniform (hA he)).trans hr))]
  simp

theorem optimal (hk : 3 ≤ Fintype.card B) (hr : 2*(Fintype.card B-1) = r)
    (hq : 0 < q) (hq' : q ≤ 1/2) (hi : (2*Fintype.card I : ℝ)*q^r = q) :
    Heavy q (bill q (family I B)) (family I B) := by
  intro A hA
  have hs : family I B ⊆ A.biUnion above := by
    intro E he
    obtain ⟨S,hs,ht⟩ := hA.1 E he
    exact mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨he,ht⟩⟩
  have hh : ((family I B).card:ℝ) ≤ ∑ S ∈ A, ((above S).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  rw [weigh hr Subset.rfl,bill_sum]
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ q^r by positivity)).trans
  rw [sum_mul]
  apply sum_le_sum
  intro S hs
  obtain ⟨hn,E,he,hm⟩ := hA.2 S hs
  exact paid hk hr hq hq' hi hn ((card_le_card hm).trans_eq ((uniform he).trans hr))

theorem exact_price (hk : 3 ≤ Fintype.card B) (hr : 2*(Fintype.card B-1) = r)
    (hi : (2*Fintype.card I : ℝ)*q^r = q) :
    (r:ℝ)*bill q (family I B) = q*(univ : Finset (Board I B)).card := by
  have he := incidence (I:=I) hk
  rw [hr] at he
  have h' : ((family I B).card:ℝ)*r =
      ((univ : Finset (Board I B)).card:ℝ)*(2*Fintype.card I) := by exact_mod_cast he
  rw [weigh hr Subset.rfl]
  calc
    _ = (family I B).card * (r:ℝ) * q^r := by ring
    _ = _ := by rw [h',mul_assoc,hi,mul_comm]

theorem subprice (hk : 3 ≤ Fintype.card B) (hq : 0 < q)
    (hA : A ⊆ family I B) (hc : ChainOnEdges A) :
    Fintype.card B * bill q A ≤ 2 * bill q (family I B) := by
  rw [weigh rfl hA,weigh rfl Subset.rfl,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  exact_mod_cast ratio_count hk hA hc

end
end Flagship.Containers.Routing.Cross.Axis
