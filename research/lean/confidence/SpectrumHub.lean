import SpectrumSum
import SpectrumCenter

/-!
# One of four covers must lie in the union of the others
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

set_option maxHeartbeats 800000 in
theorem center_exists (hw : ∀ v, 0 < w v) (hr : ranked H W 3) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hbd : B ≠ D) (hbf : B ≠ F) (hbs : B ≠ S)
    (hdf : D ≠ F) (hds : D ≠ S) (hfs : F ≠ S) (ht : T ≤ 11/7) :
    B ⊆ D ∪ F ∪ S ∨ D ⊆ B ∪ F ∪ S ∨ F ⊆ B ∪ D ∪ S ∨ S ⊆ B ∪ D ∪ F := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine sum_faces (duo_range hw hc hb hd hbd F S ht)
    (duo_range hw hc hb hf hbf D S ht) (duo_range hw hc hb hs hbs D F ht)
    (duo_range hw hc hd hf hdf B S ht) (duo_range hw hc hd hs hds B F ht)
    (duo_range hw hc hf hs hfs B D ht) (trio_range hw hc hd hf hdf S B ht)
    (trio_range hw hc hb hf hbf S D ht) (trio_range hw hc hb hd hbd S F ht)
    (trio_range hw hc hb hd hbd F S ht) (x:=mass w (solo B D F S))
    (y:=mass w (solo D B F S)) (z:=mass w (solo F B D S))
    (u:=mass w (solo S B D F)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      charges hw hb D F S ht
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      charges hw hd B F S ht
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      charges hw hf B D S ht
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      charges hw hs B D F ht
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      face_bound hw hr hc hb hd hf hs h₁
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      face_bound hw hr hc hd hb hf hs h₂
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      face_bound hw hr hc hf hb hd hs h₃
  · simpa only [solo,duo,trio,inter_assoc,inter_left_comm,inter_comm,
    union_assoc,union_left_comm,union_comm] using
      face_bound hw hr hc hs hb hd hf h₄

end
end Flagship.Containers.Routing.Precision.Spectrum
