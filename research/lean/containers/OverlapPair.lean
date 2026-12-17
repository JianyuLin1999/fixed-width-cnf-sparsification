import WeakDeletion
import OverlapBudget

/-!
# A joint insertion estimate at the precise overlap
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable [Fintype V] [DecidableEq V] {G : Graph V} {A F E E' D : Finset V}


def together (G : Graph V) (p : ℝ) (A E E' : Finset V) :=
  avg (mu p G) fun Y => mark (Opens G A E Y) * mark (Opens G A E' Y)

theorem Good.pair (h : Good G r p a) (he : E ∈ link G A d) (he' : E' ∈ link G A d)
    (hi : (E \ A) ∩ (E' \ A) = D) :
    together G p A E E' ≤ p^d * p^(d - D.card) := by
  have hsize : ((E \ A) ∪ (E' \ A)).card = d + (d - D.card) := by
    have hc := card_union_add_card_inter (E \ A) (E' \ A)
    have hle : D.card ≤ (E \ A).card := by
      rw [← hi]
      exact card_le_card inter_subset_left
    rw [hi, diff_size he, diff_size he'] at hc
    rw [diff_size he] at hle
    omega
  have hb := contains h.pp h.ps h.no_empty ((E \ A) ∪ (E' \ A))
  rw [hsize, pow_add] at hb
  refine (avg_mono (pos h.pp h.ps h.no_empty) ?_).trans hb
  intro Y
  by_cases h1 : Opens G A E Y
  · by_cases h2 : Opens G A E' Y
    · have hm := union_subset h1.2.1 h2.2.1
      rw [mark_true h1,mark_true h2,mark_true hm,mul_one]
    rw [mark_false h2,mul_zero]
    exact mark_nonneg _
  rw [mark_false h1,zero_mul]
  exact mark_nonneg _

theorem Good.empty_pair (h : Good G r p a) (he' : E' ∈ link G A d)
    (hi : (E \ A) ∩ (E' \ A) = D) (hn : ¬D.Nonempty) :
    together G p A E E' ≤ 0 := by
  refine (avg_mono (pos h.pp h.ps h.no_empty) (g:=fun _ => 0) ?_).trans
    (avg_const (mu_total h.pp h.ps h.no_empty) 0).le
  intro Y
  by_cases h1 : Opens G A E Y
  · have h2 : ¬ Opens G A E' Y := fun h₂ =>
      hn (hi ▸ h1.meet (mem_link.mp he').1 h₂.2.1)
    rw [mark_false h2,mul_zero]
  rw [mark_false h1,zero_mul]

omit [Fintype V] in
theorem in_fiber (he : E ∈ link G A d) (hD : D ⊆ E \ A) :
    (link G A d).filter (fun E' => (E \ A) ∩ (E' \ A) = D) ⊆
      link G (A ∪ D) (d - D.card) := by
  have hs := card_le_card hD
  rw [diff_size he] at hs
  have haD : Disjoint A D := disjoint_left.mpr
    (fun _ hA hmem => (mem_sdiff.mp (hD hmem)).2 hA)
  intro E' hE'
  obtain ⟨he',hi⟩ := mem_filter.mp hE'
  obtain ⟨hg,ha,hc⟩ := mem_link.mp he'
  have hDE' : D ⊆ E' := by
    rw [← hi]
    exact inter_subset_right.trans sdiff_subset
  apply mem_link.mpr
  refine ⟨hg,union_subset ha hDE',?_⟩
  rw [card_union_of_disjoint haD]
  omega

end
end Flagship.Containers.Test
