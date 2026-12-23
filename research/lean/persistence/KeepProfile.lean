import KeepLight

/-!
# The complete fixed-parameter extremal theorem
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem lightest (hn : 4 ≤ W.card) (hq : ∀ v, 0 < q v)
    (hu : u ∈ W) (hm : ∀ v ∈ W, q u ≤ q v) :
    boundAt W q (leafFactor q (W.erase u)) :=
  fun v hv => le_of_not_gt (fun h => (hm v hv).not_gt ((compare_centres hn hq hu hv).mp h))

theorem top_profile (hb : Based H W) (hn : 4 ≤ W.card) (hz : ∀ v, 0 < z v)
    (hp : Valid p) (hp' : ∀ v, 0 < p v) (hw : ∀ v, 0 < w v)
    (hu : u ∈ W) (hm : ∀ v ∈ W, z u * p u ≤ z v * p v) (hc : 0 < cubic H W z p w) :
    gap H W z p w / cubic H W z p w ≤ leafFactor (fun v => z v * p v) (W.erase u) ∧
    (gap H W z p w / cubic H W z p w = leafFactor (fun v => z v * p v) (W.erase u) ↔
      ∃ v ∈ W, trim H = spokes v (W.erase v) ∧ z v * p v = z u * p u) := by
  have hq (v : V) := mul_pos (hz v) (hp' v)
  have ha := lightest hn hq hu hm
  obtain ⟨h,he⟩ := prescribed hb (by omega) hz hp hp' hw ha hc
  refine ⟨h,he.trans ?_⟩
  constructor
  · rintro ⟨v,hv,hs,ht⟩
    refine ⟨v,hv,hs,le_antisymm (le_of_not_gt ?_) (hm v hv)⟩
    exact fun hl => ht.not_lt ((compare_centres hn hq hv hu).mpr hl)
  rintro ⟨v,hv,hs,ht⟩
  refine ⟨v,hv,hs,le_antisymm (ha v hv) (le_of_not_gt ?_)⟩
  exact fun hl => ht.symm.not_lt ((compare_centres hn hq hv hu).mp hl)

end
end Flagship.Containers.Routing.Persistence
