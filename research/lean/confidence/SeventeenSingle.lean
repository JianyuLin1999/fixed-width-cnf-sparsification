import SeventeenSinglePair

/-!
# A unique partition of the six-row into triples is impossible
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace SixChoice

/-- One small pair and two uses of the opposite pool force the first
side to cost strictly more than the second. -/
theorem side_strict (a : SixChoice W w f T J Q) (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (he : A.card = 3) (hb : RowAt f Q B) (hd : Disjoint A B)
    (hu : ∀ S, RowAt f Q S → 3 ≤ S.card → S = A ∨ S = B) :
    left W w f T B < left W w f T A := by
  have hz := a.bad.fam.three_strict ho (a.bad.separated.sub (ha.sub.1.trans a.row.sub.1)) he.ge
  obtain ⟨i,hi,hl⟩ := small_pair a.bad.fam ho he hz.le
  have hs : (∑ j ∈ A, mass w (oppositePair W f A j)) ≤
      left W w f T A - 2 + 2 * (left W w f T Q - 1 - left W w f T B) := by
    rw [←add_sum_erase A (fun j => mass w (oppositePair W f A j)) hi]
    refine add_le_add hl ?_
    calc
      _ ≤ ∑ _j ∈ A.erase i, (left W w f T Q - 1 - left W w f T B) :=
        sum_le_sum fun _ hj => pair_budget a.bad.fam ha he hb hd hu (mem_of_mem_erase hj)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,he];norm_num
  linarith only [hs,a.triple_omitted ho ha he,triple_incidence a.bad.fam ho he,a.gap]

theorem single_split (a : SixChoice W w f T J Q) (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (he : A.card = 3) (hb : RowAt f Q (Q \ A))
    (hu : ∀ S, RowAt f Q S → 3 ≤ S.card → S = A ∨ S = Q \ A) : False := by
  have ht : (Q \ A).card = 3 := by rw [card_sdiff_of_subset ha.sub.1,a.size,he]
  have hd : Disjoint A (Q \ A) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  exact (a.side_strict ho ha he hb hd hu).asymm
    (a.side_strict ho hb ht ha hd.symm fun S hs he => (hu S hs he).symm)

end SixChoice

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
