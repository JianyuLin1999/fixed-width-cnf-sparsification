import Containers

/-!
# From local link counts to weighted strict links and total edge weight

We first sum by the positive size difference. Double counting incidences of
vertices with edges of size at least two then gives the factor one half.
-/

noncomputable section
namespace Flagship.Containers
open Finset
open scoped Classical

private theorem half_tail (n : ℕ) :
    (∑ d ∈ range n, ((1:ℝ)/2)^(d+1)) + ((1:ℝ)/2)^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G : Graph V} {A C : Finset V} {q β : ℝ}

theorem strict_link_weight (hq : 0 < q) (hb : 0 < β)
    (hl : ∀ (A : Finset V) (d : ℕ), A.Nonempty → 0 < d →
      ((link G A d).card : ℝ) ≤ β * A.card / (2*q)^d)
    (ha : A.Nonempty) :
    (∑ E ∈ G with A ⊂ E, q^(E.card-A.card)) ≤ β * A.card := by
  let D := G.filter fun E => A ⊂ E
  let j := fun E : Finset V => E.card - A.card - 1
  let n := Fintype.card V
  have hd : ∀ E ∈ D, j E ∈ range n := by
    intro E he
    have ht := card_lt_card (mem_filter.mp he).2
    have hs := card_le_univ E
    unfold j n
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ d ∈ range n, ∑ E ∈ D with j E = d, q^(E.card-A.card) :=
      (sum_fiberwise_of_maps_to hd _).symm
    _ ≤ ∑ d ∈ range n, β * A.card * ((1:ℝ)/2)^(d+1) := by
      apply sum_le_sum
      intro d _
      have hsub : (D.filter fun E => j E = d) ⊆ link G A (d+1) := by
        intro E he
        obtain ⟨he,hj⟩ := mem_filter.mp he
        obtain ⟨he,hA⟩ := mem_filter.mp he
        have hs := card_lt_card hA
        unfold j at hj
        exact mem_link.mpr ⟨he,hA.1, by omega⟩
      calc
        _ ≤ ∑ E ∈ link G A (d+1), q^(E.card-A.card) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ _E ∈ link G A (d+1), q^(d+1) := by
          apply sum_congr rfl
          intro E he
          rw [(mem_link.mp he).2.2, Nat.add_sub_cancel_left]
        _ = ((link G A (d+1)).card : ℝ) * q^(d+1) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ β * A.card / (2*q)^(d+1) * q^(d+1) :=
          mul_le_mul_of_nonneg_right (hl A _ ha (Nat.succ_pos _)) (by positivity)
        _ = _ := by rw [div_pow,mul_pow,one_pow]; field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (by
        have h := half_tail n
        exact (le_add_of_nonneg_right (by positivity)).trans h.le)

theorem graph_weight_le (hq : 0 < q) (hb : 0 < β)
    (hg : ∀ E ∈ G, 2 ≤ E.card ∧ E ⊆ C)
    (hl : ∀ (A : Finset V) (d : ℕ), A.Nonempty → 0 < d →
      ((link G A d).card : ℝ) ≤ β * A.card / (2*q)^d) :
    (∑ E ∈ G, q^E.card) ≤ β*q*C.card/2 := by
  have hv : ∀ v : V, (∑ E ∈ G with {v} ⊂ E, q^E.card) ≤ q * β := by
    intro v
    calc
      _ = q * ∑ E ∈ G with {v} ⊂ E, q^(E.card - ({v} : Finset V).card) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro E he
        have h := (hg E (mem_filter.mp he).1).1
        rw [card_singleton, ← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ q * (β * ({v} : Finset V).card) :=
        mul_le_mul_of_nonneg_left (strict_link_weight hq hb hl (singleton_nonempty v)) hq.le
      _ = _ := by simp
  have hfilter : ∀ E ∈ G, (C.filter fun v => {v} ⊂ E) = E := by
    intro E he
    obtain ⟨h2, hs⟩ := hg E he
    ext v
    constructor
    · exact fun h => singleton_subset_iff.mp (mem_filter.mp h).2.1
    · intro hv
      refine mem_filter.mpr ⟨hs hv,Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr hv,?_⟩⟩
      intro heq
      rw [← heq,card_singleton] at h2
      omega
  refine (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr ?_
  calc
    _ = ∑ E ∈ G, 2 * q^E.card := mul_sum _ _ _
    _ ≤ ∑ E ∈ G, ∑ v ∈ C, if {v} ⊂ E then q^E.card else 0 := by
      apply sum_le_sum
      intro E he
      rw [← sum_filter, hfilter E he, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hg E he).1) (by positivity)
    _ = ∑ v ∈ C, ∑ E ∈ G with {v} ⊂ E, q^E.card := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_filter _ _).symm
    _ ≤ ∑ _v ∈ C, q * β := sum_le_sum fun v _ => hv v
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end Flagship.Containers
