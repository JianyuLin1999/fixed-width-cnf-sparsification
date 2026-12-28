import QuadWitnessBill
import QuadPairForce

/-!
# Two lower bounds on the mass of rows carrying all remaining labels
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

theorem Failure.witness_p (a : Failure W w f T J 5) (hn : J.card = 33)
    (hq : RowAt f J Q) (hx : extra W w f J Q < 3/2) (hp : RowAt f J P)
    (hd : Disjoint Q P) (hb : 14 ≤ P.card) (hk : K = J \ (P ∪ Q)) :
    (P.card:ℝ) * (mass w (outerDonors W f J P Q) - 1/2) <
      7 * mass w (outerDonors W f J P Q) + 1 * mass w (allDonors W f J P Q K) := by
  let U := outerDonors W f J P Q
  have hu (v) (hv : v ∈ U) : (P ∩ omissions f J v).card ≤ 8 := by
    obtain ⟨hv,hn'⟩ := mem_filter.mp hv
    exact QuadDozen.eighthalf a hn hp (hq.neighbor hv).1
      (fun h => hn' (by rw [←h]))
  have ht (v) (hv : v ∈ U) (ht : ¬ K ⊆ omissions f J v) :
      ((P ∩ omissions f J v).card:ℝ) ≤ 7 := by
    have hh := hu v hv
    obtain ⟨hv,hn'⟩ := mem_filter.mp hv
    by_contra! h
    have h₁ : 7 < (P ∩ omissions f J v).card := by exact_mod_cast h
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hn'
    rw [hk] at ht
    exact ht (a.eight_saturates hn hq hx hp hd (by omega) (hq.neighbor hv).1
      (by omega) ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩)
  have hh := a.fam.witness_cap hp.sub.1 7 1 ht (fun v hv _ => by
    norm_num
    exact_mod_cast hu v hv)
  refine lt_of_lt_of_le ?_ hh
  have h₁ := sum_lt_sum_of_nonempty hp.ne (fun i hi => a.fam.witness_demand hq hx hp hd
    (show U ⊆ pool W f J Q from filter_subset _ _) i hi)
  rw [sum_const,nsmul_eq_mul] at h₁
  exact h₁

theorem Family.witness_misses (a : Family W w f T) (hq : RowAt f J Q)
    (hk : K = J \ (P ∪ Q)) :
    (K.card:ℝ) ≤ (K.card - 1:ℝ) * mass w (outerDonors W f J P Q) +
      1 * mass w (allDonors W f J P Q K) := by
  refine a.witness_k hq hk _ _ (by linarith) ?_
  intro v _ h
  have hh := card_lt_card (show K ∩ omissions f J v ⊂ K from
    ⟨inter_subset_left,fun ht => h (ht.trans inter_subset_right)⟩)
  exact le_sub_iff_add_le.mpr (by exact_mod_cast (show (K ∩ omissions f J v).card + 1 ≤ K.card by omega))

theorem Failure.witness_low (a : Failure W w f T J 5) (ho : ∀ i, Pure H W w T (f i))
    (hq : RowAt f J Q) (hk : K = J \ (P ∪ Q)) (he : K.card = 4)
    (hz : left W w f T K < 3) :
    (K.card:ℝ) ≤ 2 * mass w (outerDonors W f J P Q) +
      2 * mass w (allDonors W f J P Q K) := by
  refine a.fam.witness_k hq hk _ _ (by rw [he];norm_num) ?_
  intro v hv h
  have hs : K ⊆ J := hk ▸ sdiff_subset
  by_contra! hh
  have h₃ : 3 ≤ (K ∩ omissions f J v).card := by
    have : 2 < (K ∩ omissions f J v).card := by exact_mod_cast hh
    omega
  have hr := (hq.neighbor (mem_filter.mp hv).1).1.tri_trace hs (by omega)
    (card_lt_card (show K ∩ omissions f J v ⊂ K from
      ⟨inter_subset_left,fun ht => h (ht.trans inter_subset_right)⟩))
  have ht := a.fam.three_strict ho (a.separated.sub (hr.sub.1.trans hs)) h₃
  linarith only [ht,hz,a.fam.price_drop hr]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
