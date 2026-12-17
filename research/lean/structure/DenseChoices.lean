import CrossGraph

/-!
# A lower bound for choices extending a partial linear system
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


def divisor (k : ℕ) := 4^k * k.factorial

theorem divisor_pos (k : ℕ) : 0 < divisor k :=
  mul_pos (by positivity) (Nat.factorial_pos _)

theorem half_sets (h : n ≤ 2*m) (hk : 4*k ≤ n) :
    n^k ≤ divisor k * m.choose k := by
  have he := Nat.pow_sub_le_descFactorial m k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  refine (Nat.pow_le_pow_left (show n ≤ 4*(m+1-k) by omega) k).trans ?_
  rw [mul_pow,divisor,mul_assoc]
  exact Nat.mul_le_mul_left _ he

def accepts (H : Graph V) (E : Finset V) := ∀ F ∈ H, (E ∩ F).card ≤ 1

def usable (H : Graph V) (k : ℕ) (S : Finset V) :=
  (S.powersetCard k).filter (accepts H)

theorem per_edge (hc : F.card = k) (W : Finset V) :
    ((W.powersetCard k).filter fun E => 1 < (E ∩ F).card).card ≤
      k^2 * W.card^(k-2) := by
  have hs : ((W.powersetCard k).filter fun E => 1 < (E ∩ F).card) ⊆
      (F.powersetCard 2).biUnion (fun P => (W.powersetCard (k-2)).image (· ∪ P)) := by
    intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨hw,hk⟩ := mem_powersetCard.mp h
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp h'
    let P := ({u,v} : Finset V)
    have hP : P ⊆ E ∩ F := insert_subset hu (singleton_subset_iff.mpr hv)
    have he' := hP.trans inter_subset_left
    refine mem_biUnion.mpr ⟨P,mem_powersetCard.mpr
      ⟨hP.trans inter_subset_right,card_pair huv⟩,mem_image.mpr ⟨E \ P,?_,sdiff_union_of_subset he'⟩⟩
    exact mem_powersetCard.mpr ⟨sdiff_subset.trans hw,by rw [card_sdiff_of_subset he',hk,card_pair huv]⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  refine (sum_le_sum (fun P _ => card_image_le (f:=fun E => E ∪ P)
    (s:=W.powersetCard (k-2)))).trans ?_
  rw [sum_const,smul_eq_mul,card_powersetCard,card_powersetCard,hc]
  exact Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.choose_le_pow ..)

theorem excluded (hc : ∀ E ∈ H, E.card = k) (S : Finset V) :
    (S.card).choose k ≤ (usable H k S).card + H.card * (k^2 * S.card^(k-2)) := by
  let C := fun F : Finset V => (S.powersetCard k).filter fun E => 1 < (E ∩ F).card
  have hs : S.powersetCard k ⊆ usable H k S ∪ H.biUnion C := by
    intro E he
    by_cases h : accepts H E
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    unfold accepts at h
    push Not at h
    obtain ⟨F,hf,hf'⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨F,hf,mem_filter.mpr ⟨he,hf'⟩⟩)
  rw [←card_powersetCard]
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fun F hf => per_edge (hc F hf) S

end
end Flagship.Containers.Routing.Cross.Dense
