import ShallowSingles

/-!
# Isolating the two-point coefficient
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem many_swap (H : Graph V) (C : Finset V) (q w : ℝ) :
    (∑ F ∈ many C, w * (bill q (through (view H C) F) / w^F.card)) =
    ∑ T ∈ view H C, ∑ F ∈ many T, w * (q^T.card / w^F.card) := by
  simp only [through,bill_sum,sum_div,mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  simp only [ite_div,zero_div,mul_ite,mul_zero]
  rw [←sum_filter]
  have he : (many C).filter (fun F => F ⊆ T) = many T := by
    ext F
    simp only [mem_filter,belong]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (inside ht),h.2⟩,h.1⟩⟩
  rw [he]


def coeff (y : ℝ) (k : ℕ) := if k = 0 then 0 else if k = 1 then y else (3*y)^k

theorem corrected (hq : 0 ≤ q) (ha : 0 < a) (ha' : a ≤ 1) (hw : a ≤ w)
    (ht : T.Nonempty) :
    (∑ F ∈ many T, w * (q^T.card / w^F.card)) ≤ q*coeff (q/a) (T.card-1) := by
  rcases lt_trichotomy T.card 2 with h | h | h
  · have he : many T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun F hf => ?_
      obtain ⟨hs,hf'⟩ := belong.mp hf
      exact (not_le.mpr h) (hf'.trans (card_le_card hs))
    rw [he,sum_empty,coeff,if_pos (by omega),mul_zero]
  · have he : many T = {T} := by
      ext F
      rw [belong,mem_singleton]
      exact ⟨fun hs => eq_of_subset_of_card_le hs.1 (h.le.trans hs.2),
        by rintro rfl; exact ⟨Subset.rfl,h.ge⟩⟩
    rw [he,sum_singleton]
    exact (entry hq ha ha' hw ht Subset.rfl).trans_eq (by simp [coeff,h])
  · have hw' := ha.trans_le hw
    have hs : many T ⊆ T.powerset.erase ∅ := by
      intro F hf
      obtain ⟨ht',hc⟩ := belong.mp hf
      exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp (by omega)),mem_powerset.mpr ht'⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      ((one_view hq ha ha' hw ht).trans_eq ?_)
    rw [coeff,if_neg (by omega),if_neg (by omega),mul_div_assoc]

theorem by_coeff (hb : Based H W) (hq : 0 ≤ q) (ha : 0 < a)
    (hw : a ≤ w) (C : Finset V)
    {f : ℕ → ℝ} (h : ∀ T ∈ view H C,
      (∑ F ∈ many T, w * (q^T.card / w^F.card)) ≤ q*f (T.card-1)) :
    kernel H q w C ≤ C.card*q + q * ∑ T ∈ view H C, f (T.card-1) := by
  have hw' := ha.trans_le hw
  rw [kernel,mul_sum,split,sum_union (separate C)]
  refine add_le_add (first_cost hb hq hw' C) ?_
  refine le_trans ?_ ((many_swap H C q w).le.trans ?_)
  · refine sum_le_sum fun F hf => ?_
    obtain ⟨hs,hc⟩ := belong.mp hf
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (restrict hb (card_pos.mp (by omega)) hs q) (by positivity)) hw'.le
  rw [mul_sum]
  exact sum_le_sum h

theorem reduced (hb : Based H W) (hq : 0 ≤ q) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : a ≤ w) (C : Finset V) :
    kernel H q w C ≤ C.card*q + q * ∑ T ∈ view H C, coeff (q/a) (T.card-1) :=
  by_coeff hb hq ha hw C (fun _ ht => corrected hq ha ha' hw (mem_view.mp ht).1)

end
end Flagship.Containers.Routing.Traces
