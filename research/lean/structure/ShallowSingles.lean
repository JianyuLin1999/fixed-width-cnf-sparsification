import ShallowBounds

/-!
# Paying for a singleton just once in the pivotal sum
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


def many (C : Finset V) := C.powerset.filter fun F => 2 ≤ F.card
def first (C : Finset V) := C.powersetCard 1

omit [DecidableEq V] in
theorem belong : F ∈ many C ↔ F ⊆ C ∧ 2 ≤ F.card := by
  rw [many,mem_filter,mem_powerset]

theorem split (C : Finset V) : C.powerset.erase ∅ = first C ∪ many C := by
  ext F
  have he : F ≠ ∅ ↔ 0 < F.card := nonempty_iff_ne_empty.symm.trans card_pos.symm
  rw [mem_erase,mem_powerset,mem_union,first,mem_powersetCard,belong,he]
  by_cases h : F ⊆ C
  · simp only [h,true_and,and_true]
    omega
  simp only [h,false_and,and_false,or_false]

omit [DecidableEq V] in
theorem separate (C : Finset V) : Disjoint (first C) (many C) := by
  refine disjoint_left.mpr fun F hf hm => ?_
  have h := (mem_powersetCard.mp hf).2
  have h' := (belong.mp hm).2
  omega

theorem buy (hb : Based H W) (hq : 0 ≤ q) (hn : F.Nonempty) : fee q H F ≤ q^F.card := by
  by_cases h : (through H F).Nonempty
  · obtain ⟨E,he⟩ := h
    have hc : Covers {F} (through H F) := by
      refine ⟨fun T ht => ⟨F,mem_singleton_self _,(mem_filter.mp ht).2⟩,?_⟩
      intro T ht
      rw [mem_singleton.mp ht]
      exact ⟨hn,E,he,(mem_filter.mp he).2⟩
    simpa [fee,bill_sum] using Half.lower (based hb F) q _ hc
  have hc : Covers ∅ (through H F) := by
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [Covers]
  exact (Half.lower (based hb F) q _ hc).trans (by rw [bill_none];positivity)

theorem first_cost (hb : Based H W) (hq : 0 ≤ q) (hw : 0 < w) (C : Finset V) :
    (∑ F ∈ first C, w*(fee q H F/w^F.card)) ≤ C.card * q := by
  have hf (F : Finset V) (h : F ∈ first C) : w*(fee q H F/w^F.card) ≤ q := by
    have hc := (mem_powersetCard.mp h).2
    have he := buy hb hq (card_pos.mp (show 0 < F.card by omega))
    rw [hc,pow_one] at he
    rwa [hc,pow_one,mul_div_cancel₀ _ hw.ne']
  refine (sum_le_sum hf).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,first,card_powersetCard,Nat.choose_one_right]

end
end Flagship.Containers.Routing.Traces
