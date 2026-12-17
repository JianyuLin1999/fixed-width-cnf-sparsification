import SharpMass
import Entropy

/-! # The refined fingerprint bound from entropy and terminal singleton events -/

noncomputable section
namespace Flagship.Containers
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def alive (B : Graph V) : Finset V := univ.filter fun v => ({v} : Finset V) ∉ B

variable {B : Graph V} {S : Finset V} {p β : ℝ} {μ : Finset V → ℝ}

@[simp] theorem mem_alive {v : V} : v ∈ alive B ↔ ({v} : Finset V) ∉ B := by
  simp [alive]

theorem subset_alive (cert : Certificate B S p β) : S ⊆ alive B := by
  intro v hv
  apply mem_alive.mpr
  intro he
  exact disjoint_left.mp (cert.fresh _ he) hv (mem_singleton_self _)

/-- Marginal inclusion and insertion probability are related by a factor p. -/
theorem singleton_inclusion (h : Terminal B μ p β) (v : V) :
    avg μ (fun Y => mark (v ∈ Y)) = p * (1 - deficit B μ {v}) := by
  let P := fun Y => v ∈ Y ∧ Legal B Y
  have hp : ∀ Y, P Y → ({v} : Finset V) ⊆ Y ∧ Legal B Y :=
    fun _ hy => ⟨singleton_subset_iff.mpr hy.1,hy.2⟩
  have he : avg μ (fun Y => mark (v ∈ Y)) = avg μ (fun Y => mark (P Y)) := by
    apply sum_congr rfl
    intro Y _
    by_cases hl : Legal B Y
    · simp [P,hl]
    · simp [h.supported Y hl]
  rw [he, insert_event h _ _ hp, card_singleton, pow_one]
  congr 1
  rw [eq_sub_iff_add_eq, deficit, ← avg_add, ← avg_const h.total 1]
  apply sum_congr rfl
  intro Y _
  by_cases hl : Legal B (insert v Y) <;> simp [P,hl]

theorem terminal_moment (h : Terminal B μ p β) :
    avg μ (fun Y => (Y.card : ℝ)) =
      p * (Fintype.card V - ∑ v : V, deficit B μ {v}) := by
  have he : (fun Y : Finset V => (Y.card : ℝ)) =
      fun Y => ∑ v : V, mark (v ∈ Y) := by
    funext Y
    rw [sum_mark]
    simp
  rw [he,avg_sum]
  simp_rw [singleton_inclusion h]
  rw [← mul_sum,sum_sub_distrib]
  simp

theorem isolated_deficit (h : Terminal B μ p β) {v : V}
    (hv : ∀ E ∈ B, v ∉ E) : deficit B μ {v} = 0 := by
  apply sum_eq_zero
  intro Y _
  by_cases hy : Legal B Y
  · have he : Legal B (Y ∪ {v}) := by
      intro E hE hs
      apply hy E hE
      intro i hi
      rcases mem_union.mp (hs hi) with hY | hY
      · exact hY
      · obtain rfl := mem_singleton.mp hY
        exact (hv E hE hi).elim
    simp only [mark_false (not_not.mpr he),mul_zero]
  · simp [h.supported Y hy]

theorem alive_deficit (h : Terminal B μ p β) {v : V}
    (hv : v ∈ alive B) : deficit B μ {v} ≤ β := by
  by_cases hex : ∃ E ∈ B, v ∈ E
  · obtain ⟨E,he,hi⟩ := hex
    have hsub : ({v} : Finset V) ⊂ E :=
      Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi,
        fun ht => mem_alive.mp hv (ht.symm ▸ he)⟩
    simpa using h.stop E he {v} (singleton_nonempty v) hsub
  · push Not at hex
    rw [isolated_deficit h hex]
    exact h.beta

theorem deficit_sum_le (cert : Certificate B S p β) :
    (∑ v : V, deficit B (mu p B) {v}) ≤
      ((Fintype.card V : ℝ) - (alive B).card) + β * (alive B \ S).card := by
  have h := cert.terminal
  have ht : ∀ v : V, deficit B (mu p B) {v} ≤
      mark (v ∉ alive B) + β * mark (v ∈ alive B \ S) := by
    intro v
    by_cases hv : v ∈ alive B
    · by_cases hs : v ∈ S
      · have hi : ∀ E ∈ B, v ∉ E :=
          fun E he => disjoint_left.mp (cert.fresh E he) hs
        simp [isolated_deficit h hi,hv,hs]
      · simpa [hv,hs] using alive_deficit h hv
    · simpa [hv] using deficit_le_one h {v}
  refine (sum_le_sum (s := univ) fun v _ => ht v).trans (le_of_eq ?_)
  rw [sum_add_distrib,← mul_sum,sum_mark,sum_mark]
  have hc : (univ.filter fun v => v ∉ alive B) = (alive B)ᶜ := by ext; simp
  rw [hc,card_compl,Nat.cast_sub (card_le_univ _),filter_mem_eq_inter,univ_inter]

omit [DecidableEq V] in
private theorem entropy_mu (hp : 0 < p) (hp' : p < 1/2) (hB : ∅ ∉ B) :
    cost p / p * avg (mu p B) (fun Y => (Y.card : ℝ)) ≤ Real.log (Z p B) := by
  have hZ : 0 < Z p B := zero_lt_one.trans_le (Z_one_le hp hp' hB)
  have he : avg (mu p B) (fun Y => (Y.card : ℝ)) =
      (∑ Y, bWeight p B Y * (Y.card : ℝ)) / Z p B := by
    unfold avg mu
    rw [sum_div]
    exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  rw [he,← mul_div_assoc, div_le_iff₀ hZ,mul_comm (Real.log _)]
  exact Z_entropy hp hp' hB

theorem certificate_cost (hp : 0 < p) (hp' : p < 1/2) (cert : Certificate B S p β) :
    β * S.card ≤ 2*p * (((Fintype.card V : ℝ) - (alive B).card) +
      β * (alive B \ S).card) := by
  have hB : ∅ ∉ B := fun he => not_nonempty_empty (cert.nonempty _ he)
  have hZ : 0 < Z p B := zero_lt_one.trans_le (Z_one_le hp hp' hB)
  have hpot : Real.log (Z p B) ≤ cost p * Fintype.card V - β * S.card :=
    (Real.log_le_iff_le_exp hZ).mpr cert.potential
  have he := entropy_mu hp hp' hB
  rw [terminal_moment cert.terminal, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at he
  have hn : 0 ≤ (Fintype.card V : ℝ) - (alive B).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ _))
  have hb := cert.terminal.beta
  calc
    _ ≤ cost p * (∑ v : V, deficit B (mu p B) {v}) := by linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left (deficit_sum_le cert) (cost_pos hp hp').le).trans
      (mul_le_mul_of_nonneg_right (cost_le hp hp') (by positivity))

theorem fingerprint_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1/256) (hb : 0 < β)
    (cert : Certificate B S (128*q) β) :
    (S.card : ℝ) ≤ 256*q * (((alive B \ S).card : ℝ) +
      ((Fintype.card V : ℝ) - (alive B).card) / β) := by
  have h := certificate_cost (by positivity) (by linarith) cert
  apply le_of_mul_le_mul_left _ hb
  exact h.trans (le_of_eq (by field_simp; ring))


/-- Keep the exact cost until subtracting the fingerprint vertices.
The denominator 1-p then cancels on the two sides. -/
theorem fingerprint_128 (hp : 0 < p) (hp' : p < 1/2) (hβ : 0 < β)
    (cert : Certificate B S p β) :
    (S.card : ℝ) ≤ p * (((alive B).card : ℝ) +
      ((Fintype.card V : ℝ) - (alive B).card) / β) := by
  have hB : ∅ ∉ B := fun he => not_nonempty_empty (cert.nonempty _ he)
  have hZ : 0 < Z p B := zero_lt_one.trans_le (Z_one_le hp hp' hB)
  have hpot : Real.log (Z p B) ≤ cost p * Fintype.card V - β * S.card :=
    (Real.log_le_iff_le_exp hZ).mpr cert.potential
  have he := entropy_mu hp hp' hB
  rw [terminal_moment cert.terminal, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at he
  have hn : 0 ≤ (Fintype.card V : ℝ) - (alive B).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ _))
  have hb := cert.terminal.beta
  have h₁ : 0 < 1-p := by linarith
  have hc : cost p ≤ p/(1-p) := by
    unfold cost
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p/(1-p))]
  have h₂ : β*S.card ≤ (p/(1-p)) *
      (((Fintype.card V:ℝ) - (alive B).card) + β*(alive B \ S).card) := by
    calc
      _ ≤ cost p * (∑ v : V, deficit B (mu p B) {v}) := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (deficit_sum_le cert) (cost_pos hp hp').le).trans
        (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [card_sdiff_of_subset (subset_alive cert),
    Nat.cast_sub (card_le_card (subset_alive cert)), div_mul_eq_mul_div,
    le_div_iff₀ h₁] at h₂
  rw [mul_add, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hβ]
  linarith

end Flagship.Containers
