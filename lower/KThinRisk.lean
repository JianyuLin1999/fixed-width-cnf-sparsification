import LocalBarrier
import Mathlib.Data.Nat.Choose.Bounds

/-! Counting the letters rescued by a negative literal of a representative. -/
namespace FixedWidthKernel.Thin
open Finset Phase9.LocalBarrier
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def riskK (k h s p : ℕ) := k*(h-(p+1)).choose (s-(p+1))
def riskTotalK (k h s : ℕ) := ∑ p∈range k,h.choose p * riskK k h s p

omit [DecidableEq V] in
private theorem all_keys_bound (K : Finset (Finset V)) (k s : ℕ) (wid : ∀ P∈K,P.card<k) :
    (∑ P∈K,riskK k (Fintype.card V) s P.card)≤riskTotalK k (Fintype.card V) s := by
  classical
  let f := riskK k (Fintype.card V) s
  have split : (∑ P∈K,f P.card)= ∑ j∈range k,(K.filter (fun P=>P.card=j)).card*f j := by
    rw [←sum_fiberwise_of_maps_to (g:=Finset.card) (t:=range k)
      (fun P hP=>mem_range.mpr (show P.card<k from by have := wid P hP; omega)) (fun P=>f P.card)]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _P ∈ K.filter (fun P=>P.card=j),f j := sum_congr rfl fun P hP => congrArg f (mem_filter.mp hP).2
      _ = _ := by simp
  change (∑ P∈K,f P.card)≤_
  rw [split]
  apply sum_le_sum
  intro j _
  have sub : K.filter (fun P=>P.card=j) ⊆ (univ : Finset V).powersetCard j := by
    intro P hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hp).2⟩
  apply Nat.mul_le_mul_right _ (by simpa using card_le_card sub)

theorem uniform_test (K : Finset (Finset V)) (N : Finset V → Finset V) (k s : ℕ) (hs : k≤s)
    (bounds : ∀ P∈K,P.card<k ∧ (N P).card≤k ∧ Disjoint P (N P)) :
    ((level s).filter (survives K N)).card ≤ ((level s).filter (avoids K)).card+riskTotalK k (Fintype.card V) s := by
  classical
  let X (P : Finset V) := (N P).biUnion (flower s P)
  have sub : (level s).filter (survives K N) ⊆ (level s).filter (avoids K) ∪ K.biUnion X := by
    intro Z hZ
    obtain ⟨hl,good⟩ := mem_filter.mp hZ
    by_cases av : avoids K Z
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,av⟩)
    · obtain ⟨P,hp,bad⟩ : ∃ P∈K,P⊆Z := by simpa [avoids] using av
      obtain ⟨u,un,uz⟩ := good P hp bad
      exact mem_union_right _ (mem_biUnion.mpr ⟨P,hp,mem_biUnion.mpr
        ⟨u,un,mem_filter.mpr ⟨hl,insert_subset uz bad⟩⟩⟩)
  have localBound (P) (hp : P∈K) : (X P).card ≤ riskK k (Fintype.card V) s P.card := by
    obtain ⟨p2,n3,dis⟩ := bounds P hp
    have one (u) (hu : u∈N P) := flower_count s P u (fun h=> disjoint_left.mp dis h hu) (by omega)
    calc
      _ ≤ ∑ u∈N P,(flower s P u).card := card_biUnion_le
      _ = ∑ _u∈N P,(Fintype.card V-(P.card+1)).choose (s-(P.card+1)) := sum_congr rfl one
      _ ≤ _ := by simp only [sum_const,Nat.nsmul_eq_mul,riskK];exact Nat.mul_le_mul_right _ n3
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans
    ((sum_le_sum localBound).trans (all_keys_bound K k s fun P hp => (bounds P hp).1))) _))

/-- The normalized rescue mass is at most k² s^k /(h-k).
Only the two sides of the inequality are multiplied out. -/
theorem risk_bound (k h s : ℕ) (hk : 0<k) (ss : k≤s) (sh : s≤h) :
    (h-k)*riskTotalK k h s ≤ k^2*s^k*h.choose s := by
  have sp : 0<s := lt_of_lt_of_le hk ss
  have each (p : ℕ) (hp : p∈range k) :
      (h-k)*(h.choose p * riskK k h s p) ≤ k*s^k*h.choose s := by
    have pp := mem_range.mp hp
    have ep := risk_identity h s p (by omega) sh
    have up0 := Nat.mul_le_mul (Nat.choose_le_pow s p) (Nat.sub_le s p)
    have up : s.choose p * (s-p) ≤ s^k := by
      calc
        _ ≤ s^p*s := up0
        _ = s^(p+1) := (pow_succ ..).symm
        _ ≤ _ := Nat.pow_le_pow_right sp (by omega)
    calc
      (h-k)*(h.choose p*riskK k h s p) ≤ (h-p)*(h.choose p*riskK k h s p) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = k*((h-p)*(h.choose p*(h-(p+1)).choose (s-(p+1)))) := by unfold riskK;ring
      _ = k*((h.choose s)*(s.choose p)*(s-p)) := by rw [ep]
      _ ≤ k*s^k*h.choose s := by nlinarith only [Nat.mul_le_mul_left (k*h.choose s) up]
  unfold riskTotalK
  rw [mul_sum]
  calc
    _ ≤ ∑ _p∈range k,k*s^k*h.choose s := sum_le_sum each
    _ = _ := by simp;ring
end FixedWidthKernel.Thin
