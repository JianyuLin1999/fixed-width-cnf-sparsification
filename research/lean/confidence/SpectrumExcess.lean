import SpectrumHalf
import SpectrumTable

/-!
# A pointwise two-term union bound for missed covers
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def absent (S X : Finset V) : ℝ := if Disjoint S X then 1 else 0

def overlap (f : Fin n → Finset V) (i j : Fin n) (X : Finset V) : ℝ :=
  if i = j then 0 else absent (f i ∪ f j) X

theorem cover_legal (h : Hits (singles S) H) (hs : Disjoint S X) : Legal H X := by
  intro E he hx
  obtain ⟨F,hf,hf'⟩ := h.1 E he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  exact disjoint_left.mp hs hv (hx (singleton_subset_iff.mp hf'))

theorem excess (f : Fin n → Finset V) (hc : ∀ i, Hits (singles (f i)) H) (X : Finset V) :
    (∑ i, absent (f i) X) ≤ okay H X + ∑ i, ∑ j, overlap f i j X := by
  have ha (S : Finset V) : 0 ≤ absent S X := by unfold absent; split <;> norm_num
  have ho (i j) : 0 ≤ overlap f i j X := by
    unfold overlap; split; exact le_rfl; exact ha _
  have hp (i) : 0 ≤ ∑ j, overlap f i j X := sum_nonneg fun j _ => ho i j
  by_cases h : ∃ k, Disjoint (f k) X
  · obtain ⟨k,hk⟩ := h
    have hs (i) : absent (f i) X ≤
        (if i = k then 1 else 0) + ∑ j, overlap f i j X := by
      by_cases he : i = k
      · subst i; simpa [absent,hk] using hp k
      rw [if_neg he,zero_add]
      have ht := single_le_sum (f:=fun j => overlap f i j X)
        (fun j _ => ho i j) (mem_univ k)
      simpa only [overlap,if_neg he,absent,disjoint_union_left,hk,and_true] using ht
    have ht := sum_le_sum (s:=univ) fun i _ => hs i
    rw [sum_add_distrib] at ht
    simpa [okay,cover_legal (hc k) hk] using ht
  push Not at h
  simpa [absent,h] using add_nonneg (okay_nn H X) (sum_nonneg (s:=univ) fun i _ => hp i)

omit [DecidableEq V] [DecidableEq I] in
theorem sum_mean [Fintype I] (W : Finset V) (w : V → ℝ) (t : ℝ)
    (f : I → Finset V → ℝ) :
    mean W w t (fun X => ∑ i, f i X) = ∑ i, mean W w t (f i) := by
  unfold mean
  rw [←mul_sum]
  congr 1
  simp_rw [mul_sum]
  exact sum_comm

omit [DecidableEq V] in
theorem add_mean (W : Finset V) (w : V → ℝ) (t : ℝ) (f g : Finset V → ℝ) :
    mean W w t (fun X => f X + g X) = mean W w t f + mean W w t g := by
  simpa only [one_mul] using Profile.linear W w t 1 1 f g

end
end Flagship.Containers.Routing.Precision.Spectrum
