import SoftLong
import DegreeTune

/-!
# Combining unrestricted short edges with weighted pair bounds
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

/-- Only edges longer than the cutoff contribute to the pair condition. -/
def beyond (H : Graph V) (m : ℕ) := H.filter fun E => 4*m < E.card

theorem mixed (hb : Based H W) (hm : 0 < m) (hl : Light (beyond H m) x)
    (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q) (hr : 256*q ≤ t*x^2)
    (ht : 256*(m:ℝ)*q ≤ t) (ht' : t ≤ 1) :
    Pays H W q t (t/(4*q)) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  let A := H.filter fun E => ¬4*m < E.card
  let B := beyond H m
  have hs : A ∪ B = H := (union_comm _ _).trans (filter_union_filter_not_eq _ _)
  have ha : ranked A W (4*m) := by
    intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact ⟨(hb E h).1,(hb E h).2,le_of_not_gt h'⟩
  have h₁ : Pays A W q t (t/(25/16*q)) := by
    rw [show (25:ℝ)/16 = (1+1/4)^2 by norm_num]
    exact Degree.tuned_short ha (by omega) hq (by norm_num) (by norm_num)
      (by push_cast;linarith)
  have h₂ : Pays B W q t (t/(9/4*q)) := by
    refine long (fun E h => hb E (mem_filter.mp h).1) hl ?_ hx hu hq hr ht'
    intro S h
    have hh : 4*m < S.card := (mem_filter.mp h).2
    omega
  have h := Degree.join hp hq (by norm_num : 0 < (25:ℝ)/16) (by norm_num : 0 < (9:ℝ)/4)
    (show Based (A ∪ B) W by rw [hs];exact hb) h₁ h₂
  rw [hs] at h
  obtain ⟨G,hg,he⟩ := h
  refine ⟨G,hg,le_trans (mul_le_mul_of_nonneg_right ?_ (bill_pos hq.le G)) he⟩
  exact div_le_div_of_nonneg_left hp.le (by positivity) (by linarith)

theorem reduced (hb : Based H W) (hm : 0 < m) (hl : Light (beyond (trim H) m) x)
    (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q) (hr : 256*q ≤ t*x^2)
    (ht : 256*(m:ℝ)*q ≤ t) (ht' : t ≤ 1) :
    Pays H W q t (t/(4*q)) :=
  Degree.extend hb (le_trans (by positivity) ht) (trim_subset _) (trim_cover _)
    (mixed (fun E he => hb E (trim_subset _ he)) hm hl hx hu hq hr ht ht')

end
end Flagship.Containers.Routing.Soft
