import ReuseLarge

/-!
# An exponential bound on the expected total weight
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

theorem simultaneous (h : ReadTree P U i) (hu : U ⊆ W)
    (hq : 0 < q) (hs : Scale b t i) : ∃ x, Record P U W q b t i x := by
  induction h with
  | leaf v => exact ⟨_,one v (singleton_subset_iff.mp hu) hq hs⟩
  | @both P Q U T i j hP hQ hd ih jh =>
    obtain ⟨x,hx⟩ := ih (subset_union_left.trans hu) (hs.reduce hP.bound (le_max_left i j))
    obtain ⟨y,hy⟩ := jh (subset_union_right.trans hu) (hs.reduce hQ.bound (le_max_right i j))
    exact ⟨_,hx.both hy hP.bound hQ.bound hd hP.outside hQ.outside hq hs⟩
  | @any P Q U T i j hP hQ hd ih jh =>
    obtain ⟨x,hx⟩ := ih (subset_union_left.trans hu) (hs.reduce hP.bound (by omega))
    obtain ⟨y,hy⟩ := jh (subset_union_right.trans hu) (hs.reduce hQ.bound (by omega))
    exact hx.join hy hP hQ hd hq hs

theorem budget (h : ReadTree P U i) (hu : U ⊆ W)
    (hq : 0 < q) (hs : Scale b t i) : Lists P U W q b t 1 := by
  obtain ⟨x,hx⟩ := simultaneous h hu hq hs
  exact hx.2.2.2.mono (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by linarith [hs.lower,hs.time]) hx.1)))

end
end Flagship.Containers.Routing.Reused
