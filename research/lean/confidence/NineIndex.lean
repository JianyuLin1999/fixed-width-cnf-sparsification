import NineFinal

/-!
# Rank-two leading constants through price four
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

theorem nine_price (h : Feasible 2 T 9) : 4 ≤ T := by
  by_contra! ht
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system h
  exact (show Nine.System H W w T f from ⟨hw,hr,hc,hi,hp,ht⟩).impossible

theorem at_most_eight (hT : 0 ≤ T) (ht : T < 4) : index 2 T ≤ 8 := by
  by_contra! hn
  exact ht.not_ge (nine_price ((criterion (by decide) hT (n:=8)).mp hn))

theorem graph_eight (hT : 3 ≤ T) (ht : T < 4) : index 2 T = 8 := by
  refine le_antisymm (at_most_eight (by linarith) ht) ?_
  exact powers (r:=2) (m:=3) (by decide) (by simpa using hT)

theorem graph_floor (hT : 0 ≤ T) (ht : T ≤ 4) : index 2 T = 2 ^ ⌊T⌋₊ := by
  have hb : ⌊T⌋₊ ≤ 4 := Nat.floor_le_of_le (by exact_mod_cast ht)
  have hl := Nat.floor_le hT
  have hu := Nat.lt_floor_add_one T
  interval_cases ⌊T⌋₊ <;> push_cast at hl hu
  · exact below_one (by decide) hT (by linarith)
  · exact graph_two (by linarith) (by linarith)
  · exact graph_four (by linarith) (by linarith)
  · exact graph_eight (by linarith) (by linarith)
  rw [show T = 4 by linarith]
  simpa using graph_integer 4

end
end Flagship.Containers.Routing.Precision.Spectrum
