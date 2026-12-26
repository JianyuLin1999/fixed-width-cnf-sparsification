import HeavyCurve
import HeavyFlow

/-!
# Edges meeting the second block in exactly one vertex
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}

variable {A B : Finset V} {i : V} {s : ℝ}

/-- A vertex in the second block is useful if forcing it leaves an edge
supported entirely in the first block. -/
def active (H : Graph V) (A B : Finset V) :=
  B.filter (fun v => ∃ E ∈ H, v ∈ E ∧ E.erase v ⊆ A)

theorem active_cover (hH : ranked H (B ∪ A) r)
    (hl : ∀ E ∈ H, (E ∩ B).card ≤ 1) (h : ¬∃ E ∈ H, E ⊆ A) :
    Hits (singles (active H A B)) H := by
  constructor
  · intro E he
    obtain ⟨v,hv,ha⟩ := not_subset.mp (fun hs => h ⟨E,he,hs⟩)
    have hb := (mem_union.mp ((hH E he).2.1 hv)).resolve_right ha
    have hs : E.erase v ⊆ A := by
      intro u hu
      obtain ⟨hne,hEu⟩ := mem_erase.mp hu
      apply (mem_union.mp ((hH E he).2.1 hEu)).resolve_left
      exact fun huB => hne (card_le_one.mp (hl E he)
        u (mem_inter.mpr ⟨hEu,huB⟩) v (mem_inter.mpr ⟨hv,hb⟩))
    have hm : v ∈ active H A B := mem_filter.mpr ⟨hb,E,he,hv,hs⟩
    exact ⟨{v},mem_image_of_mem _ hm,singleton_subset_iff.mpr hv⟩
  intro F hF
  obtain ⟨v,_,rfl⟩ := mem_image.mp hF
  exact singleton_nonempty v

theorem active_forced (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hH : ranked H (B ∪ A) (k+1)) (hw : ∀ v, 0 < w v)
    (hh : ∀ v ∈ A, 1 ≤ w v) (hi : i ∈ active H A B)
    (ho : ∀ v ∈ A, trial (outside H {v}) (A \ {v}) B w t s ∅ ≤
      value t k (T-w v) s) :
    trial H A B w t s {i} ≤ forced t k T s := by
  obtain ⟨E,he,hv,ha⟩ := (mem_filter.mp hi).2
  have hk : (E.erase i).card ≤ k := by
    have hc := (hH E he).2.2
    rw [card_erase_of_mem hv]
    omega
  have hsub : E ⊆ {i} ∪ E.erase i := by rw [singleton_union,insert_erase hv]
  have hm := miss_mono ht hk
  have hp := cap_pos ht k hst
  have hq := hm.trans ((miss_mono ht (Nat.le_succ _)).trans (cap_lower ht k hst))
  rw [forced,le_div_iff₀ hp,mul_comm]
  exact (scan hw ht hs he hsub ha hh hp hq ho).trans
    (mul_le_mul_of_nonneg_right hm (exp_nonneg _))

/-- Once the useful sites cover the graph, the differential comparison
uses only the price of that cover and the induction bounds off a site. -/
theorem active_bound (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hH : ranked H (B ∪ A) (k+1)) (hw : ∀ v, 0 < w v)
    (hh : ∀ v ∈ A, 1 ≤ w v) (hc : Costly H w T)
    (ha : Hits (singles (active H A B)) H)
    (ho : ∀ x, 0 ≤ x → x ≤ t → ∀ v ∈ A, trial (outside H {v}) (A \ {v}) B w t x ∅ ≤
      value t k (T-w v) x) :
    trial H A B w t s ∅ ≤ value t k T s := by
  have hM := hc _ ha
  rw [sites_price] at hM
  refine compare (Z:=fun x => trial H A B w t x ∅) ht hs hst hM
    (trial_le_one hw ht le_rfl H A B ∅) (trial_deriv H A B w t) ?_
  intro x hx hxt
  exact slope_le hw ht hx (filter_subset _ _) fun _ hi =>
    active_forced ht hx hxt hH hw hh hi (ho x hx hxt)

end
end Flagship.Containers.Routing.Precision.Heavy
