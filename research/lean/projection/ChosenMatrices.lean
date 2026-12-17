import PrecisionGap

/-!
# Selection under an exact budget for the incidence set
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

variable {X Y L R : Type} [Fintype L] [Fintype R]
    {P : Side X L} {Q : Side Y R} {q m a b r s z K : ℝ} {u : Test}

def chosen (P : Side X L) (Q : Side Y R) (q m a r K : ℝ) (u : Test) :=
  (selected P Q q m a r u).filter fun H => (H.card:ℝ) ≤ K

theorem chosen_mass (h : Local P Q q m a b u) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hf : Real.exp (failRate L R u.ρ r q s) ≤ 1/(32*a^4))
    (ho : mass (source q) (univ.filter fun H : Matrix L R => ¬((H.card:ℝ) ≤ K)) ≤ 1/(32*a^4)) :
    1/(8*a^4) ≤ mass (source q) (chosen P Q q m a r K u) := by
  have ht := target_pos h.left.toBase h.right.toBase q
  let prop := fun H : Matrix L R => Spans H u.ρ r ∧ (H.card:ℝ) ≤ K
  have hh : (univ.filter fun H => ¬prop H) ⊆
      (univ.filter fun H => ¬Spans H u.ρ r) ∪
        (univ.filter fun H : Matrix L R => ¬((H.card:ℝ) ≤ K)) := by
    intro H he
    simp only [mem_filter,prop,mem_union] at he ⊢
    tauto
  have he : mass (source q) (univ.filter fun H => ¬prop H) ≤ 1/(16*a^4) := by
    refine le_trans (mass_mono (source_nn hq) hh) ((mass_union (source_nn hq) _ _).trans
      ((add_le_add ((spans_failure L R hq hs _ _).trans hf) ho).trans ?_))
    have := h.positive
    exact le_of_eq (by field_simp; ring)
  have ha := select_mass (source_nn hq) ht h.positive (total q) (countPairs P Q) (both P Q q m)
    prop (count_mean h.left.toBase h.right.toBase hq) (count_second h.left h.right hq h.positive.le)
    (fun _ _ => both_nn _ _ _ _ _) (both_mean h.left h.right hq h.positive.le) (by convert he using 2; congr 1)
  simpa only [chosen,selected,filter_filter,and_assoc,prop] using ha

theorem choose_matrix [Nonempty L] [DecidableEq (X × Y)] (h : Local P Q q m a b u) (hu : Valid u L R)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hf : Real.exp (failRate L R u.ρ r q s) ≤ 1/(32*a^4))
    (ho : mass (source q) (univ.filter fun H : Matrix L R => ¬((H.card:ℝ) ≤ K)) ≤ 1/(32*a^4))
    (dict : Finset (Finset (X × Y)))
    (gap : dict.card * (2 * Real.exp (q*Real.exp z*(2*u.J) - z*r)) <
      u.π^u.v * (1/(8*a^4))) :
    ∃ H : Matrix L R, (H.card:ℝ) ≤ K ∧ ∀ W ∈ dict, Inaccurate u.τ u.π (pairs P Q H) W := by
  have hh := chosen_mass h hq hs hf ho
  obtain ⟨H,he,hh'⟩ := avoid (leftLabels P) (rightLabels Q) (pairs P Q) dict hu
    (source_nn hq) (small_tail L R hq hz (2*u.J) r) (Real.exp_pos _).le
    (I:=chosen P Q q m a r K u) (fun _ h₀ => (mem_filter.mp (mem_filter.mp h₀).1).2.2.2)
    (fun _ _ => safe_pairs _ _ _) (fun _ h₀ => selected_spread h hu.β _ (mem_filter.mp h₀).1)
    (gap.trans_le (mul_le_mul_of_nonneg_left hh (pow_nonneg hu.π.le _)))
  exact ⟨H,(mem_filter.mp he).2,fun W hW => weak hu.τ hu.π.le (hh' W hW)⟩

end
end Robust
