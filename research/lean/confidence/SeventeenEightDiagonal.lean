import SeventeenEightFour

/-!
# A missing pair and its complement on four labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B : Finset I}

theorem FourTrace.paid (b : FourTrace W w f T J Q A l) (hi : i ∈ A)
    {U : Finset V} (hs : U ⊆ f i \ core W f A) : mass w U ≤ left W w f T A := by
  refine (b.six.bad.fam.mono hs).trans ?_
  have h : mass w (f i \ core W f A) + mass w (core W f A) ≤ T :=
    (sum_sdiff (core_in hi)).le.trans (b.six.bad.fam.weight i)
  exact le_sub_iff_add_le.mpr h

theorem FourTrace.missing (b : FourTrace W w f T J Q A l) (hp : p ∈ A) :
    ∃ q ∈ A, p ≠ q ∧ ¬RowAt f A {p,q} := by
  by_contra! h
  let E := A.erase p
  have hE : E.card = 3 := by unfold E; rw [card_erase_of_mem hp,b.size]
  have he (q) (hq : q ∈ E) : RowAt f A {p,q} ∧ ({p,q} : Finset I).card = 2 := by
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    exact ⟨h q hq (Ne.symm hn),by simp [Ne.symm hn]⟩
  let U (q) := (living W f A).filter fun v => omissions f A v = A \ {p,q}
  have hd : (E : Set I).PairwiseDisjoint U := by
    intro i hi j hj hn
    refine disjoint_left.mpr fun v hv hv' => ?_
    have hx := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
    have hm : i ∈ A \ ({p,j} : Finset I) := mem_sdiff.mpr ⟨h₂,by simp [h₁,hn]⟩
    have ht : i ∈ A \ ({p,i} : Finset I) := hx.symm ▸ hm
    exact (mem_sdiff.mp ht).2 (by simp)
  have h₁ : 3 * (5/6:ℝ) ≤ mass w (E.biUnion U) := by
    rw [mass,sum_biUnion hd]
    have ht : (∑ _q ∈ E, (5/6:ℝ)) ≤ ∑ q ∈ E, ∑ v ∈ U q, w v :=
      sum_le_sum fun q hq => (b.pair_mass (he q hq).1 (he q hq).2).le
    simpa [sum_const,nsmul_eq_mul,hE] using ht
  have h₂ : E.biUnion U ⊆ f p \ core W f A := by
    refine biUnion_subset.mpr fun q hq => ?_
    exact Sides.full_paid (b.pair_opp (he q hq).1 (he q hq).2) hp
      (fun h => (mem_sdiff.mp h).2 (by simp))
  linarith only [h₁,b.paid hp h₂,b.low]

theorem FourTrace.forbid_pair (b : FourTrace W w f T J Q A l)
    (hne : p ≠ q) (hn : ¬RowAt f A {p,q})
    (hr : RowAt f A R) (hp' : p ∈ R) (hq' : q ∈ R) : False := by
  have hh : ({p,q}: Finset I) ⊆ R := insert_subset hp' (singleton_subset_iff.mpr hq')
  have hh' : ({p,q}: Finset I).card = 2 := by simp [hne]
  exact hn ((eq_of_subset_of_card_le hh ((b.small _ hr).trans_eq hh'.symm)).symm ▸ hr)

theorem FourTrace.diagonals (b : FourTrace W w f T J Q A l)
    (hp : p ∈ A) :
    ∃ q ∈ A, ∃ i ∈ A, ∃ j ∈ A, p ≠ i ∧ p ≠ j ∧ ∀ R, RowAt f A R →
      (p ∈ R → q ∈ R → False) ∧ (i ∈ R → j ∈ R → False) := by
  obtain ⟨q,hq,hne,hn⟩ := b.missing hp
  have hs : ({p,q} : Finset I) ⊆ A := insert_subset hp (singleton_subset_iff.mpr hq)
  have he : (A \ ({p,q} : Finset I)).card = 2 := by
    rw [card_sdiff_of_subset hs,b.size]
    simp [hne]
  obtain ⟨i,j,hij,hh⟩ := card_eq_two.mp he
  have hu : ({i,j} : Finset I) ⊆ A := hh ▸ sdiff_subset
  have hm : ¬RowAt f A {i,j} := by
    intro h
    rw [←hh] at h
    have ht := b.pair_opp h he
    rw [Finset.sdiff_sdiff_eq_self hs] at ht
    exact hn ht
  exact ⟨q,hq,i,hu (by simp),j,hu (by simp),
    (fun h => (mem_sdiff.mp (show p ∈ A \ ({p,q} : Finset I) by rw [hh,h];simp)).2 (by simp)),
    (fun h => (mem_sdiff.mp (show p ∈ A \ ({p,q} : Finset I) by rw [hh,h];simp)).2 (by simp)),
    fun _ hr =>
    ⟨b.forbid_pair hne hn hr,b.forbid_pair hij hm hr⟩⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
