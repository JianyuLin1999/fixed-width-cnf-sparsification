import SplitGridBound

/-!
# The full staircase for multiples of one half or one third
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

/-- Each point has an integral number of units of size 1/k. -/
def OnGrid (w : V → ℝ) (k : ℕ) : Prop :=
  ∀ v, ∃ n : ℕ, (k:ℝ) * w v = n

theorem OnGrid.total (g : OnGrid w k) (S : Finset V) :
    ∃ n : ℕ, (k:ℝ) * mass w S = n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [mass]⟩
  | @insert v S hv ih =>
    obtain ⟨a,ha⟩ := g v
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,?_⟩
    unfold mass at *
    rw [sum_insert hv,mul_add,ha,hb,Nat.cast_add]

theorem OnGrid.half (g : OnGrid w 2) : GridGap w (1/2) := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro S h
    obtain ⟨n,hn⟩ := g.total S
    norm_num at hn
    have hl : 2 < n := by exact_mod_cast (show (2:ℝ) < n by linarith)
    have hx : (3:ℝ) ≤ n := by exact_mod_cast hl
    linarith
  intro S _
  obtain ⟨n,hn⟩ := g.total S
  norm_num at hn
  rcases le_or_gt n 2 with h|h
  · have ht : (n:ℝ) ≤ 2 := by exact_mod_cast h
    left
    linarith
  right
  rcases eq_or_lt_of_le (show 3 ≤ n from h) with he|he
  · rw [←he] at hn
    norm_num at hn
    exact Or.inl ⟨by linarith,by linarith⟩
  have ht : (4:ℝ) ≤ n := by exact_mod_cast he
  right
  linarith

theorem OnGrid.third (g : OnGrid w 3) : GridGap w (2/3) := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro S h
    obtain ⟨n,hn⟩ := g.total S
    norm_num at hn
    have hl : 3 < n := by exact_mod_cast (show (3:ℝ) < n by linarith)
    have hx : (4:ℝ) ≤ n := by exact_mod_cast hl
    linarith
  intro S _
  obtain ⟨n,hn⟩ := g.total S
  norm_num at hn
  rcases le_or_gt n 4 with h|h
  · have ht : (n:ℝ) ≤ 4 := by exact_mod_cast h
    left
    linarith
  right
  rcases eq_or_lt_of_le (show 5 ≤ n from h) with he|he
  · rw [←he] at hn
    norm_num at hn
    exact Or.inl ⟨by linarith,by linarith⟩
  have ht : (6:ℝ) ≤ n := by exact_mod_cast he
  right
  linarith

theorem Family.half (h : Family W w f T) (g : OnGrid w 2) (hu : T < m+1)
    (J : Finset I) : J.card ≤ 2^m := by
  have hl (i : I) : mass w (f i) ≤ m+1/2 := by
    obtain ⟨n,hn⟩ := g.total (f i)
    norm_num at hn
    have ht : n < 2*m+2 := by
      exact_mod_cast (show (n:ℝ) < 2*m+2 by linarith [h.weight i])
    have he : (n:ℝ) ≤ 2*m+1 := by exact_mod_cast (show n ≤ 2*m+1 by omega)
    linarith
  have hh : Family W w f (m+1/2) := ⟨h.pos,h.inj,hl,h.unit⟩
  exact hh.grid_card g.half le_rfl J

theorem Family.third (h : Family W w f T) (g : OnGrid w 3) (hu : T < m+1)
    (J : Finset I) : J.card ≤ 2^m := by
  have hl (i : I) : mass w (f i) ≤ m+2/3 := by
    obtain ⟨n,hn⟩ := g.total (f i)
    norm_num at hn
    have ht : n < 3*m+3 := by
      exact_mod_cast (show (n:ℝ) < 3*m+3 by linarith [h.weight i])
    have he : (n:ℝ) ≤ 3*m+2 := by exact_mod_cast (show n ≤ 3*m+2 by omega)
    linarith
  have hh : Family W w f (m+2/3) := ⟨h.pos,h.inj,hl,h.unit⟩
  exact hh.grid_card g.third le_rfl J

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
