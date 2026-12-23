import ShallowGroups

/-!
# The cost of any subfamily with bounded crossing depth
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


variable [Fintype V]

omit [DecidableEq B] [DecidableEq J] in
theorem Layout.total (hn : Layout R s m) :
    ∑ i, ((site (R i)).card : ℝ) = Fintype.card V * (m:ℝ) := by
  have h (i : J) : (site (R i)).card =
      ∑ v : V, (if v ∈ site (R i) then 1 else 0 : ℕ) := by
    simp
  have hv (v : V) : ∑ i, (if v ∈ site (R i) then 1 else 0 : ℕ) = m := by
    rw [←sum_filter,sum_const,hn.2.2]
    simp
  have ht : ∑ i, (site (R i)).card = Fintype.card V * m := by
    simp_rw [h]
    rw [sum_comm]
    simp only [hv,sum_const,card_univ,smul_eq_mul]
  exact_mod_cast ht

omit [DecidableEq J] in
theorem Layout.small (hn : Layout R s m) (hs : 2 ≤ s) (hk : 3 ≤ k)
    (hH : regular H k univ) (hA : A ⊆ allRows R H)
    (hx : Exposed A ∨ Depth A (s-2)) (hq : 0 < q)
    (hm : m*q^s = q) (hb : 0 ≤ b) :
    ∃ C, Covers C A ∧ (s*(k:ℝ))*bill (b*q) C ≤ b^s*q*Fintype.card V := by
  have hr := fun G hg => (hH.2 G hg).2
  have ht := (hn.pattern hH.1).sub hA
  have ha : ChainOnEdges A := by
    rcases hx with h|h
    · apply ht.chain (by omega) _ h
      intro E he
      rw [hn.uniform hr (hA he)]
      nlinarith
    · exact ht.depth h (by omega)
  choose L hc he using fun i =>
    (hn.1 i).cheap hs (by omega : 0 < k) hr ha (mul_nonneg hb hq.le)
  refine ⟨_,merge hA hc,?_⟩
  refine (mul_le_mul_of_nonneg_left (join_prices (mul_nonneg hb hq.le) L)
    (show 0 ≤ s*(k:ℝ) by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
  rw [←sum_mul,hn.total,mul_pow]
  rw [show Fintype.card V*(m:ℝ)*(b^s*q^s) = b^s*(m*q^s)*Fintype.card V by ring,hm]

end
end Flagship.Containers.Routing.Traces.Rows
