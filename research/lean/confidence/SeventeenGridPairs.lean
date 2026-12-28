import SeventeenSupport

/-!
# A weighted six-vertex graph with more than eight units of edge weight
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {t : I → I → ℝ} {b : ℝ}

/-- Pair weights are counted in both orientations. -/
def total (t : I → I → ℝ) (A B : Finset I) := ∑ i ∈ A, ∑ j ∈ B, t i j

structure Budget (Q : Finset I) (t : I → I → ℝ) (b : ℝ) : Prop where
  size : Q.card = 6
  nn : 0 ≤ b
  symm : ∀ i j, t i j = t j i
  diag : ∀ i, t i i = 0
  cap : ∀ i ∈ Q, ∀ j ∈ Q, t i j ≤ b
  edge : ∀ i ∈ Q, ∀ j ∈ Q, t i j ≠ 0 →
    ∀ k ∈ Q, k ≠ i → k ≠ j → t k i + t k j ≤ b
  lower : 16*b < total t Q Q

namespace Budget
variable (a : Budget Q t b)
include a

theorem split (hs : A ⊆ Q) :
    total t Q Q = total t A A + total t (Q \ A) (Q \ A) + 2 * total t A (Q \ A) := by
  have h (R : Finset I) : total t R (Q \ A) + total t R A = total t R Q := by
    rw [total,total,total,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_sdiff hs
  have hs' : total t (Q \ A) Q + total t A Q = total t Q Q := sum_sdiff hs
  have hh : total t (Q \ A) A = total t A (Q \ A) := by
    rw [total,total,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => a.symm j i
  linarith only [h A,h (Q \ A),hs',hh]

private theorem triple (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    total t {i,j,k} {i,j,k} ≤ 4*b := by
  have h : t i j + t i k + t j k ≤ 2*b := by
    by_cases he : t i j = 0
    · linarith only [he,a.cap i hi k hk,a.cap j hj k hk]
    have hh := a.edge i hi j hj he k hk hik.symm hjk.symm
    rw [a.symm k i,a.symm k j] at hh
    linarith only [hh,a.cap i hi j hj]
  simp [total,hij,hik,hjk,a.diag,a.symm j i,a.symm k i,a.symm k j]
  linarith only [h]

private theorem inside (hs : A ⊆ Q) (he : A.card = 3) : total t A A ≤ 4*b := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp he
  exact a.triple (hs (by simp)) (hs (by simp)) (hs (by simp)) hij hik hjk

private theorem triangle (hi : i ∈ Q) (hj : j ∈ Q) (hk : k ∈ Q)
    (hij : t i j ≠ 0) (hik : t i k ≠ 0) (hjk : t j k ≠ 0) : False := by
  have nij : i ≠ j := fun e => hij (e ▸ a.diag j)
  have nik : i ≠ k := fun e => hik (e ▸ a.diag k)
  have njk : j ≠ k := fun e => hjk (e ▸ a.diag k)
  let A : Finset I := {i,j,k}
  have hs : A ⊆ Q := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have he : A.card = 3 := card_eq_three.mpr ⟨i,j,k,nij,nik,njk,rfl⟩
  have ho : (Q \ A).card = 3 := by rw [card_sdiff_of_subset hs,a.size,he]
  have h₁ : total t A A ≤ 3*b := by
    have h := a.edge i hi j hj hij k hk nik.symm njk.symm
    have h' := a.edge i hi k hk hik j hj nij.symm njk
    have h'' := a.edge j hj k hk hjk i hi nij nik
    simp only [a.symm k i,a.symm k j,a.symm j i] at h h'
    simp [A,total,nij,nik,njk,a.diag,a.symm j i,a.symm k i,a.symm k j]
    linarith only [h,h',h'']
  have h₂ : total t A (Q \ A) ≤ 9*b/2 := by
    rw [total,sum_comm]
    calc
      _ ≤ ∑ _l ∈ Q \ A, 3*b/2 := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
        simp only [A,mem_insert,mem_singleton,not_or] at hn
        simp [A,nij,nik,njk,a.symm i l,a.symm j l,a.symm k l]
        linarith only [a.edge i hi j hj hij l hl hn.1 hn.2.1,
          a.edge i hi k hk hik l hl hn.1 hn.2.2,a.edge j hj k hk hjk l hl hn.2.1 hn.2.2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,ho]; push_cast; ring
  linarith only [a.split hs,h₁,h₂,a.inside (A:=Q \ A) sdiff_subset ho,a.lower]

private theorem high : ∃ x ∈ Q, 2 < (Q.filter fun j => t x j ≠ 0).card := by
  by_contra! h
  have he : total t Q Q ≤ ∑ _i ∈ Q, 2*b := by
    refine sum_le_sum fun i hi => ?_
    rw [←sum_filter_ne_zero]
    calc
      _ ≤ ∑ _j ∈ Q.filter (fun j => t i j ≠ 0), b :=
        sum_le_sum fun j hj => a.cap i hi j (mem_filter.mp hj).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i hi) a.nn
  rw [sum_const,nsmul_eq_mul,a.size] at he
  push_cast at he
  linarith only [a.nn,he,a.lower]

private theorem opposite (hs : A ⊆ Q) (he : A.card = 3)
    (hz : ∀ i ∈ A, ∀ j ∈ A, t i j = 0) :
    ∀ i ∈ Q \ A, ∀ j ∈ Q \ A, t i j = 0 := by
  intro i hi j hj
  by_contra hn
  have hij : i ≠ j := fun e => hn (e ▸ a.diag j)
  have ho : (Q \ A).card = 3 := by rw [card_sdiff_of_subset hs,a.size,he]
  have hp : ({i,j} : Finset I) ⊆ Q \ A := insert_subset hi (singleton_subset_iff.mpr hj)
  have hk : ((Q \ A) \ {i,j}).card = 1 := by
    rw [card_sdiff_of_subset hp,ho,card_pair hij]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((Q \ A) \ {i,j}).card by omega)
  obtain ⟨hk,hnk⟩ := mem_sdiff.mp hk
  simp only [mem_insert,mem_singleton,not_or] at hnk
  have heq : ({i,j,k} : Finset I) = Q \ A :=
    eq_of_subset_of_card_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
      (by rw [ho]; simp [hij,Ne.symm hnk.1,Ne.symm hnk.2])
  have ht : total t A (Q \ A) ≤ ∑ _l ∈ A, 2*b := by
    refine sum_le_sum fun l hl => ?_
    have h₁ : l ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ hl)
    have h₂ : l ≠ j := fun e => (mem_sdiff.mp hj).2 (e ▸ hl)
    rw [←heq]
    simp [hij,Ne.symm hnk.1,Ne.symm hnk.2]
    linarith only [a.edge i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 hn l (hs hl) h₁ h₂,
      a.cap l (hs hl) k (mem_sdiff.mp hk).1]
  rw [sum_const,nsmul_eq_mul,he] at ht
  push_cast at ht
  have h₀ : total t A A = 0 := sum_eq_zero fun i hi => sum_eq_zero (hz i hi)
  linarith only [a.split hs,h₀,ht,a.inside (A:=Q \ A) sdiff_subset ho,a.lower]

/-- The support is bipartite with both parts of size three. -/
theorem parts : ∃ A ⊆ Q, A.card = 3 ∧ (∀ i ∈ A, ∀ j ∈ A, t i j = 0) ∧
    ∀ i ∈ Q \ A, ∀ j ∈ Q \ A, t i j = 0 := by
  obtain ⟨x,hx,h⟩ := a.high
  obtain ⟨i,hi,j,hj,k,hk,nij,nik,njk⟩ := two_lt_card.mp h
  let A : Finset I := {i,j,k}
  have hh : A ⊆ Q.filter (fun j => t x j ≠ 0) :=
    insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have hs := hh.trans (filter_subset _ _)
  have he : A.card = 3 := card_eq_three.mpr ⟨i,j,k,nij,nik,njk,rfl⟩
  have hz : ∀ i ∈ A, ∀ j ∈ A, t i j = 0 := fun i hi j hj =>
    by_contra fun hn => a.triangle hx (hs hi) (hs hj) (mem_filter.mp (hh hi)).2
      (mem_filter.mp (hh hj)).2 hn
  exact ⟨A,hs,he,hz,a.opposite hs he hz⟩

end Budget
end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
