import InsertionVariance

/-!
# When the exponential insertion condition forces bounded link loads
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable [Fintype V] [DecidableEq V] {G : Graph V} {A F E E' D : Finset V}


theorem Good.total (h : Good G r p a) (hr : 0 < r) (hg : 0 < gap r a)
    (d : ℕ) (A : Finset V) (ha : A.Nonempty) :
    discount r a ^ d * load G p A d ≤ 1 := by
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      have hs : (link G A 0).card ≤ 1 := by
        have he : ∀ E ∈ link G A 0, A = E := by
          intro E hE
          obtain ⟨_,hs,he⟩ := mem_link.mp hE
          exact eq_of_subset_of_card_le hs (by omega)
        exact card_le_one.mpr fun E hE E' hE' => (he E hE).symm.trans (he E' hE')
      simpa [load] using (show ((link G A 0).card:ℝ) ≤ 1 by exact_mod_cast hs)
    rcases (link G A d).eq_empty_or_nonempty with he|he
    · simp [load,he]
    obtain ⟨E,hh⟩ := he
    obtain ⟨hh,hs,hc⟩ := mem_link.mp hh
    have h₁ := h.small E hh
    have ht := h.tested A (h.minimal E hh A (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs,
        fun he => by subst E;omega⟩))
    refine (h.step (discount_pos hr hg) hg (discount_budget hr (by omega) a) ih ha
      (by omega)).trans ?_
    linarith only [ht,pow_nonneg h.nn A.card]

theorem Good.local_bound (h : Good G r p a) (hr : 0 < r) (hg : 0 < gap r a)
    (ha : A.Nonempty) (hd : 0 < d) :
    load G p A d ≤ (2*r / gap r a ^ 2)^d * deficit G (mu p G) A := by
  have hm := pos h.pp h.ps h.no_empty
  have hn : 0 ≤ deficit G (mu p G) A :=
    sum_nonneg (fun Y _ => mul_nonneg (hm _) (mark_nonneg _))
  rcases (link G A d).eq_empty_or_nonempty with he|he
  · simp only [load,he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨E,he⟩ := he
  obtain ⟨hh,_,hc⟩ := mem_link.mp he
  have h₁ := h.small E hh
  have hu := discount_pos hr hg
  have hx := h.step hu hg (discount_budget hr (by omega : d ≤ r) a)
    (fun t _ B hb => h.total hr hg t B hb) ha hd
  rw [show 2*(r:ℝ) / gap r a ^ 2 = (discount r a)⁻¹ by rw [discount,inv_div],
    inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos hu _),mul_comm]
  exact hx

/-- A finite uniform bound, quantified independently of size and activation probability. -/
def UniformLinks (r : ℕ) (a : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : Graph V) (p : ℝ), Good G r p a →
    ∀ (A : Finset V) (d : ℕ), A.Nonempty → 0 < d → load G p A d ≤ C^d

theorem uniform_of_positive (hr : 0 < r) (hg : 0 < gap r a) : UniformLinks r a := by
  refine ⟨(discount r a)⁻¹,inv_pos.mpr (discount_pos hr hg),?_⟩
  intro V _ _ G p h A d ha _
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos (discount_pos hr hg) _),mul_comm]
  exact h.total hr hg _ _ ha

end
end Flagship.Containers.Test
