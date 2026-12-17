import Containers

/-!
# Global occurrence and size estimates for signed CNF partitions

The input is the finite signed link bound. We retain its partition and remove
only the pieces with no satisfying assignment. In particular the clause count
is at most the number of literal occurrences, also when the alphabet is empty.
-/

noncomputable section
namespace Flagship.Containers
open Finset
open scoped Classical

variable {X : Type*}

def occLimit (r : ℕ) (ε : ℝ) : ℝ :=
  (65536 * r * Real.log (2 / ε) / ε)^(r-1) / r

def literalCount (G : Graph (Lit X)) : ℕ := ∑ E ∈ G, E.card

variable [DecidableEq X]

def literalOcc (G : Graph (Lit X)) (l : Lit X) : ℕ :=
  (G.filter fun E => l ∈ E).card

def variableOcc (G : Graph (Lit X)) (x : X) : ℕ :=
  literalOcc G (x,true) + literalOcc G (x,false)

omit [DecidableEq X] in
theorem clauses_le_literals {G : Graph (Lit X)} {x : X → Bool} (hs : Satisfies G x) :
    G.card ≤ literalCount G := by
  calc
    _ = ∑ _E ∈ G, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro E hE
      obtain ⟨l,hl,_⟩ := hs E hE
      exact card_pos.mpr ⟨l,hl⟩

theorem literalCount_eq_sum [Fintype X] (G : Graph (Lit X)) :
    literalCount G = ∑ l : Lit X, literalOcc G l := by
  unfold literalCount literalOcc
  simp only [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  simp

private theorem degree_split {G : Graph (Lit X)} {r : ℕ}
    (hw : ∀ E ∈ G, E.card ≤ r) (l : Lit X) :
    literalOcc G l ≤ 1 + ∑ d ∈ range (r-1), (link G {l} (d+1)).card := by
  let T := (range (r-1)).biUnion fun d => link G {l} (d+1)
  have hs : (G.filter fun E => l ∈ E) ⊆ insert {l} T := by
    intro E hE
    obtain ⟨hE, hl⟩ := mem_filter.mp hE
    have hd := hw E hE
    by_cases he : E = {l}
    · exact mem_insert.mpr (Or.inl he)
    have hsub : ({l} : Finset (Lit X)) ⊆ E := singleton_subset_iff.mpr hl
    have hlt : 1 < E.card := by
      have h' := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm he⟩)
      simpa using h'
    refine mem_insert.mpr (Or.inr (mem_biUnion.mpr
      ⟨E.card-2,mem_range.mpr (by omega),mem_link.mpr ⟨hE,hsub,?_⟩⟩))
    rw [card_singleton]
    omega
  calc
    _ ≤ (insert {l} T).card := card_le_card hs
    _ ≤ T.card + 1 := card_insert_le _ _
    _ ≤ _ := by rw [Nat.add_comm]; exact Nat.add_le_add_left card_biUnion_le _

private theorem geometric_tail {B : ℝ} (hb : 2 ≤ B) (j : ℕ) :
    (∑ d ∈ range j, B^(d+1)) ≤ 2 * B^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : 0 ≤ B := by linarith
    have ht := mul_le_mul_of_nonneg_left hb (pow_nonneg hn j)
    rw [sum_range_succ, pow_succ]
    linarith

private theorem base_large {r : ℕ} {ε : ℝ} (hr : 2 ≤ r) (he : 0 < ε) (h1 : ε ≤ 1) :
    4 * (r : ℝ) ≤ 65536 * r * Real.log (2 / ε) / ε := by
  have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  rw [le_div_iff₀ he]
  have ht : 4*ε ≤ 65536 * Real.log (2 / ε) := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]

theorem literalOcc_le {G : Graph (Lit X)} {r : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (he : 0 < ε) (h1 : ε ≤ 1)
    (hw : ∀ E ∈ G, E.card ≤ r)
    (hl : ∀ (A : Finset (Lit X)) (d : ℕ), A.Nonempty → 0 < d →
      ((link G A d).card : ℝ) ≤
        (A.card : ℝ) / (8 * r) * (65536 * r * Real.log (2 / ε) / ε)^d)
    (l : Lit X) : (literalOcc G l : ℝ) ≤ occLimit r ε / 2 := by
  let B := 65536 * (r : ℝ) * Real.log (2 / ε) / ε
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hB : 4 * (r : ℝ) ≤ B := base_large hr he h1
  have hb : 2 ≤ B := by linarith
  have hbig : 4 * (r : ℝ) ≤ B^(r-1) := by
    refine hB.trans ?_
    simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ r-1 by omega)
  calc
    _ ≤ 1 + ∑ d ∈ range (r-1), ((link G {l} (d+1)).card : ℝ) := by
      exact_mod_cast degree_split hw l
    _ ≤ 1 + 1 / (8 * (r : ℝ)) * ∑ d ∈ range (r-1), B^(d+1) := by
      rw [mul_sum]
      apply add_le_add_right
      apply sum_le_sum
      intro d _
      simpa [B] using hl {l} (d+1) (singleton_nonempty l) (Nat.succ_pos d)
    _ ≤ 1 + 1 / (8 * (r : ℝ)) * (2 * B^(r-1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (geometric_tail hb _) (by positivity))
    _ ≤ _ := by
      change _ ≤ B^(r-1) / r / 2
      field_simp
      linarith

theorem variableOcc_le {G : Graph (Lit X)} {r : ℕ} {ε : ℝ}
    (h : ∀ l, (literalOcc G l : ℝ) ≤ occLimit r ε / 2) (x : X) :
    (variableOcc G x : ℝ) ≤ occLimit r ε := by
  rw [variableOcc, Nat.cast_add]
  linarith [h (x,true), h (x,false)]

theorem literalCount_le [Fintype X] {G : Graph (Lit X)} {r : ℕ} {ε : ℝ}
    (h : ∀ l, (literalOcc G l : ℝ) ≤ occLimit r ε / 2) :
    (literalCount G : ℝ) ≤ Fintype.card X * occLimit r ε := by
  rw [literalCount_eq_sum,Nat.cast_sum]
  calc
    _ ≤ ∑ _l : Lit X, occLimit r ε / 2 := sum_le_sum fun l _ => h l
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Lit,Fintype.card_prod,
        Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
      ring

variable [Fintype X]

/-- Every surviving piece has a model, the original width and link bounds,
per-polarity and per-variable occurrence bounds, and explicit size bounds. -/
def OccurrenceBound (H : Graph (Lit X)) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (K : Graph (Lit X)) (out : Finset (Lit X) → Graph (Lit X)),
    (K.card : ℝ) ≤ (2 : ℝ) ^ (ε * Fintype.card X) ∧
    (∀ x : X → Bool, (Satisfies H x ↔ ∃ S ∈ K, Satisfies (out S) x) ∧
      ∀ S ∈ K, ∀ T ∈ K, Satisfies (out S) x → Satisfies (out T) x → S = T) ∧
    ∀ S ∈ K, (∃ x, Satisfies (out S) x) ∧
      (∀ E ∈ out S, E.card ≤ r) ∧
      (∀ (A : Finset (Lit X)) (d : ℕ), A.Nonempty → 0 < d →
        ((link (out S) A d).card : ℝ) ≤
          (A.card : ℝ) / (8 * r) * (65536 * r * Real.log (2 / ε) / ε)^d) ∧
      (∀ l, (literalOcc (out S) l : ℝ) ≤ occLimit r ε / 2) ∧
      (∀ v, (variableOcc (out S) v : ℝ) ≤ occLimit r ε) ∧
      (out S).card ≤ literalCount (out S) ∧
      ((out S).card : ℝ) ≤ Fintype.card X * occLimit r ε ∧
      (literalCount (out S) : ℝ) ≤ Fintype.card X * occLimit r ε

theorem occurrence_bound {H : Graph (Lit X)} {r : ℕ} {ε : ℝ}
    (h : SignedBound H r ε) (hr : 2 ≤ r) (he : 0 < ε) (h1 : ε ≤ 1) :
    OccurrenceBound H r ε := by
  obtain ⟨K,out,hk,hcov,hlocal⟩ := h
  refine ⟨K.filter fun S => ∃ x, Satisfies (out S) x, out,
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hk, ?_, ?_⟩
  · intro x
    obtain ⟨hiff,huniq⟩ := hcov x
    rw [hiff]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨S,hs,hS⟩
      exact ⟨S,mem_filter.mpr ⟨hs,x,hS⟩,hS⟩
    · rintro ⟨S,hs,hS⟩
      exact ⟨S,(mem_filter.mp hs).1,hS⟩
    · exact fun S hs T ht => huniq S (mem_filter.mp hs).1 T (mem_filter.mp ht).1
  · intro S hs
    obtain ⟨hs,x,hx⟩ := mem_filter.mp hs
    obtain ⟨hw,hl⟩ := hlocal S hs
    have hocc := literalOcc_le hr he h1 hw hl
    have htot := literalCount_le hocc
    have hcl := clauses_le_literals hx
    exact ⟨⟨x,hx⟩,hw,hl,hocc,variableOcc_le hocc,hcl,(Nat.cast_le.mpr hcl).trans htot,htot⟩

end Flagship.Containers
