import RoutingMass

/-!
# The normalized partition sum at a vertex decision

A yes answer costs log (1+t) as well as the entropy deficit. Keeping both
terms allows the final undecided vertices to pay for themselves.
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

def base (t β : ℝ) := (1-β) * Real.log (1+t)

def yes (t β : ℝ) := Real.log (1+t) - Real.log (1-β)

def budget (t β : ℝ) (H : Graph V) (S W : Finset V) : ℝ :=
  yes t β * S.card + min (base t β * W.card) (Real.log (sectionMass t H S W))

theorem normalized_drop (ht : 0 < t) (hs : Legal H S)
    (hl : Real.log (sectionMass t H S W) < base t β * W.card) :
    ∃ v ∈ W, (1+t) * sectionMass t H (insert v S) (W.erase v) ≤
      (1-β) * sectionMass t H S W := by
  let Z := sectionMass t H S W
  have hz : 0 < Z := zero_lt_one.trans_le (at_least_one ht.le hs W)
  let L := Real.log (1+t)
  have hL : 0 < L := Real.log_pos (by linarith)
  let c := (1+t)*L/t
  have hc : c*t = (1+t)*Real.log (1+t) := div_mul_cancel₀ _ ht.ne'
  have ent := downset_entropy ht.le hc (fun Y => Legal H (S ∪ Y))
    (fun _ _ hy hx => hy.mono (union_subset_union_right hx)) W
  rw [←sum_yes, ←mul_assoc, hc] at ent
  by_contra! h
  have hsum : W.card * ((1-β) * Z) ≤
      (1+t) * ∑ v ∈ W, sectionMass t H (insert v S) (W.erase v) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := W) (fun v hv => (h v hv).le)
  apply lt_irrefl (Z * Real.log Z)
  calc
    _ < Z * (base t β * W.card) := mul_lt_mul_of_pos_left hl hz
    _ = L * (W.card * ((1-β)*Z)) := by unfold L base; ring
    _ ≤ L * ((1+t) * ∑ v ∈ W, sectionMass t H (insert v S) (W.erase v)) :=
      mul_le_mul_of_nonneg_left hsum hL.le
    _ = (1+t)*L * (∑ v ∈ W, sectionMass t H (insert v S) (W.erase v)) := by ring
    _ ≤ _ := ent

theorem yes_le (ht : 0 < t) (hb : β < 1) (hs : Legal H S)
    (hv : v ∉ S) (hi : Legal H (insert v S))
    (hl : Real.log (sectionMass t H S W) < base t β * W.card)
    (hy : (1+t) * sectionMass t H (insert v S) (W.erase v) ≤
      (1-β) * sectionMass t H S W) :
    budget t β H (insert v S) (W.erase v) ≤ budget t β H S W := by
  have ht' : 0 < 1+t := by positivity
  have hb' : 0 < 1-β := sub_pos.mpr hb
  have hz := zero_lt_one.trans_le (at_least_one ht.le hs W)
  have hp := zero_lt_one.trans_le (at_least_one ht.le hi (W.erase v))
  have h := Real.log_le_log (mul_pos ht' hp) hy
  rw [Real.log_mul ht'.ne' hp.ne', Real.log_mul hb'.ne' hz.ne'] at h
  unfold budget
  rw [card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one, min_eq_right hl.le]
  apply (add_le_add_right (min_le_right _ _) _).trans
  unfold yes
  linarith

theorem no_le (ht : 0 < t) (hs : Legal H S)
    (hl : Real.log (sectionMass t H S W) < base t β * W.card) (v : V) :
    budget t β H S (W.erase v) ≤ budget t β H S W := by
  have hz := zero_lt_one.trans_le (at_least_one ht.le hs (W.erase v))
  unfold budget
  rw [min_eq_right hl.le]
  exact add_le_add_right ((min_le_right _ _).trans
    (Real.log_le_log hz (no_decreases ht.le H S W v))) _

end Decision
end
end Flagship.Containers.Routing
