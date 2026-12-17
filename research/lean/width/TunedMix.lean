import TunedRate
import Template

/-!
# Two sources of error and the smaller of the two exponents
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Template
variable {Ω W : Type*} {T : Finset Ω} {V : Finset W}


def exceptionalBound (k d m : ℕ) : ℝ := (2:ℝ)^(-((m:ℝ) * capacity k d / 256000))

theorem capacity_le (k d : ℕ) : capacity k d ≤ (k:ℝ)*d :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)

theorem combine_errors (a : Valid k d) (hm : 512000 ≤ (m:ℝ)*capacity k d) :
    exceptionalBound k d m + Restore.cutoff d (m * slots d) ≤
      pieceMass (1/512000) k d m := by
  have h : Restore.cutoff d (m * slots d) ≤ exceptionalBound k d m := by
    refine (Template.cutoff_le a.hd m).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hh : capacity k d ≤ (d:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]
  apply (add_le_add_right h (exceptionalBound k d m)).trans
  rw [← two_mul,exceptionalBound,show (2:ℝ)*2^(-((m:ℝ)*capacity k d / 256000)) =
    (2:ℝ)^(1 + -((m:ℝ)*capacity k d / 256000)) by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  linarith only [hm]

theorem onePiece_of_templates (a : Valid k d) (hm : 512000 ≤ (m:ℝ)*capacity k d)
    (ht : T.Nonempty) (hv : V.Nonempty)
    {F : CNF (size k d m)} (read : Ω → W → Assignment (size k d m))
    (legal : ∀ u ∈ T, ∀ w ∈ V, read u w ∈ sol F)
    (bounds : ∀ G : CNF (size k d m), proper G → width k G → sol G ⊆ sol F →
      ((charged k d m G).card : ℝ) ≤ threshold k d m →
      ∃ bad : Ω → Prop, frac T bad ≤ exceptionalBound k d m ∧
        ∀ u ∈ T, ¬ bad u → frac V (fun w => read u w ∈ sol G) ≤
          Restore.cutoff d (m * slots d)) :
    OnePiece (1/512000) k d m F (sampleLaw (ht.product hv) (fun z => read z.1 z.2)) := by
  apply onePiece_of_samples
  · intro z hz
    exact legal _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  · intro G hp hw hs hc
    obtain ⟨bad, he, hg⟩ := bounds G hp hw hs hc
    exact (good_bad_bound ht hv (fun u w => read u w ∈ sol G) bad
      (Restore.cutoff_pos _ _).le he hg).trans (combine_errors a hm)


def specifiedBound (k d : ℕ) : ℝ :=
  (2 : ℝ)^(-(20 * (k : ℝ) * half d))

def blockBound (k d : ℕ) : ℝ :=
  (2 : ℝ)^(-((10 * (k : ℝ) - 1) * slots d))

theorem block_failure (T : Finset Ω) (free : Ω → Finset (Fin (slots d)))
    (each : ∀ S : Finset (Fin (slots d)), S.card = half d →
      frac T (fun u => ∀ j ∈ S, j ∉ free u) ≤ specifiedBound k d) :
    frac T (fails free) ≤ blockBound k d := by
  apply (subset_union T univ (fails free)
    (fun S u => ∀ j ∈ S, j ∉ free u) (half d)
    (p := specifiedBound k d) (by unfold specifiedBound; positivity) _ (fun S _ => each S)).trans
  · rw [card_univ, Fintype.card_fin, specifiedBound, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h : (slots d : ℝ) ≤ 2 * (half d : ℝ) := by
      exact_mod_cast (show slots d ≤ 2 * half d by unfold half; omega)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · intro u _ h
    have hq : half d ≤ (free u)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      unfold half
      unfold fails at h
      omega
    obtain ⟨S, hs⟩ := powersetCard_nonempty.mpr hq
    exact ⟨S, subset_univ _, (mem_powersetCard.mp hs).2,
      fun _ hj => mem_compl.mp ((mem_powersetCard.mp hs).1 hj)⟩

end
end Flagship.Tuned
