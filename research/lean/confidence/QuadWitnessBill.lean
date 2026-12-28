import QuadDistribution

/-!
# Counting coverage on rows that reach beyond one side
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K : Finset I} {U X : Finset V} {b c : ℝ} {v₀ : V}

def outerDonors (W : Finset V) (f : I → Finset V) (J P Q : Finset I) :=
  (pool W f J Q).filter fun v => ¬ omissions f J v ⊆ P

def allDonors (W : Finset V) (f : I → Finset V) (J P Q K : Finset I) :=
  (outerDonors W f J P Q).filter fun v => K ⊆ omissions f J v

theorem Family.witness_cap (a : Family W w f T)
    (hs : S ⊆ J) (b c : ℝ)
    (ht : ∀ v ∈ U, ¬ K ⊆ omissions f J v → ((S ∩ omissions f J v).card:ℝ) ≤ b)
    (hu : ∀ v ∈ U, K ⊆ omissions f J v → ((S ∩ omissions f J v).card:ℝ) ≤ b + c) :
    (∑ i ∈ S, mass w (U \ f i)) ≤ b * mass w U +
      c * mass w (U.filter fun v => K ⊆ omissions f J v) := by
  rw [incidences hs,mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  split
  next h => linarith only [mul_le_mul_of_nonneg_left (hu _ hv h) (a.pos v)]
  next h => linarith only [mul_le_mul_of_nonneg_left (ht _ hv h) (a.pos v)]

theorem Family.witness_demand (a : Family W w f T) (hq : RowAt f J Q)
    (hx : extra W w f J Q < 3/2) (hp : RowAt f J P) (hd : Disjoint Q P)
    (hs : U ⊆ pool W f J Q) (i) (hi : i ∈ P) :
    mass w U - 1/2 < mass w (U \ f i) := by
  have h₁ : 1 ≤ mass w (pool W f J Q \ f i) := by
    rw [pool_charge (hp.sub.1 hi)]
    exact a.charge hq (hp.sub.1 hi) (fun h => disjoint_left.mp hd h hi)
  have h₂ : mass w (pool W f J Q \ f i) + mass w (pool W f J Q ∩ f i) = extra W w f J Q := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  have h₃ : mass w (U \ f i) + mass w (U ∩ f i) = mass w U := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  have h₄ := a.mono (inter_subset_inter hs (Subset.rfl : f i ⊆ f i))
  linarith only [h₁,h₂,h₃,h₄,hx]

theorem Family.witness_k (a : Family W w f T) (hq : RowAt f J Q)
    (hk : K = J \ (P ∪ Q)) (b c : ℝ) (hu : (K.card:ℝ) ≤ b + c)
    (ht : ∀ v ∈ outerDonors W f J P Q, ¬ K ⊆ omissions f J v →
      ((K ∩ omissions f J v).card:ℝ) ≤ b) :
    (K.card:ℝ) ≤ b * mass w (outerDonors W f J P Q) +
      c * mass w (allDonors W f J P Q K) := by
  have hs : K ⊆ J := hk ▸ sdiff_subset
  refine le_trans ?_ (a.witness_cap hs b c ht (fun _ _ _ => le_trans
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) hu))
  rw [show (K.card:ℝ) = ∑ _i ∈ K, (1:ℝ) by simp]
  refine sum_le_sum fun i hi => ?_
  rw [hk] at hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hh : 1 ≤ mass w (pool W f J Q \ f i) := by
    rw [pool_charge hi]
    exact a.charge hq hi (fun h => hn (mem_union_right _ h))
  refine hh.trans (a.mono ?_)
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,fun h =>
    hn (mem_union_left _ (h (mem_omissions.mpr ⟨hi,hv'⟩)))⟩,hv'⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
